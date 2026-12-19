import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Proof of the link Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1 (odd weird numbers below 10^21, slots 3^1 exactly, 7^1+, 11^1+, 17^1+, 23^1 exactly, 29^1 exactly, next prime 31, 3 primes left). Kernel-checked window search with derived roots (worker s191, building on s182 and s175). -/

namespace Erdos470S191i1x1


/- Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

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




/- Part 2a: verified subset-sum interval lists (from the s156 box files of `bdolan02`) -/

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

private def covd (ivs : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  ivs.any (fun iv => decide (iv.1 ≤ x) && decide (x ≤ iv.2))

private lemma covd_spec {S : Finset ℕ} {ivs : List (ℕ × ℕ)} {x : ℕ} (hv : ValidIvs S ivs)
    (h : covd ivs x = true) : ∃ T ⊆ S, ∑ d ∈ T, d = x := by
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hv iv hiv x hc.1 hc.2

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private lemma validIvs_mul {N : ℕ} {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) {m : ℕ}
    (hm : m ≠ 0) : ValidIvs (N * m).divisors ivs := by
  by_cases hN0 : N = 0
  · rw [hN0, zero_mul]; rw [hN0] at hv; exact hv
  · exact validIvs_sub (Nat.divisors_subset_of_dvd (mul_ne_zero hN0 hm) (dvd_mul_right N m)) hv

/- Part 2: products over factor lists, the search and its soundness (s165) -/

private def pp (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod
private def ps (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod

private lemma pp_nil : pp [] = 1 := rfl
private lemma ps_nil : ps [] = 1 := rfl
private lemma pp_cons (p e : ℕ) (l : List (ℕ × ℕ)) : pp ((p, e) :: l) = p ^ e * pp l := by
  simp [pp]
private lemma ps_cons (p e : ℕ) (l : List (ℕ × ℕ)) : ps ((p, e) :: l) = sigmaPE p e * ps l := by
  simp [ps]
private lemma pp_append (a b : List (ℕ × ℕ)) : pp (a ++ b) = pp a * pp b := by
  simp [pp, List.map_append, List.prod_append]
private lemma ps_append (a b : List (ℕ × ℕ)) : ps (a ++ b) = ps a * ps b := by
  simp [ps, List.map_append, List.prod_append]

private lemma pp_pos : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, 0 < x.1) → 0 < pp l
  | [], _ => by simp [pp]
  | (p, e) :: t, h => by
    rw [pp_cons]
    have hp : 0 < p := h (p, e) (by simp)
    exact Nat.mul_pos (pow_pos hp e) (pp_pos t (fun x hx => h x (by simp [hx])))

private lemma sigma_pp (l : List (ℕ × ℕ)) (h1 : ∀ x ∈ l, x.1.Prime)
    (h2 : l.Pairwise (fun x y => x.1 < y.1)) : ∑ d ∈ (pp l).divisors, d = ps l :=
  sum_divisors_eq_prod_sigmaPE l h1 h2

private lemma two_lt_sigma {n : ℕ} (hn : 0 < n) (hW : n.Weird) : 2 * n < ∑ d ∈ n.divisors, d := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  have h1 : n < ∑ i ∈ n.properDivisors, i := hW.1
  omega

private lemma tail_ratio {p : ℕ} (hp : 2 ≤ p) : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1) →
    ps ys * (p - 1) ^ ys.length ≤ pp ys * p ^ ys.length
  | [], _ => by simp [pp, ps]
  | (q, a) :: t, h => by
    have hq : p ≤ q := h (q, a) (by simp)
    have ih := tail_ratio hp t (fun y hy => h y (by simp [hy]))
    have h1 := sigmaPE_mul_sub_lt_of_le hp hq a
    rw [ps_cons, pp_cons, List.length_cons, pow_succ, pow_succ]
    calc sigmaPE q a * ps t * ((p - 1) ^ t.length * (p - 1))
        = (sigmaPE q a * (p - 1)) * (ps t * (p - 1) ^ t.length) := by ring
      _ ≤ (q ^ a * p) * (pp t * p ^ t.length) := Nat.mul_le_mul h1.le ih
      _ = q ^ a * pp t * (p ^ t.length * p) := by ring

private lemma tail_size {p : ℕ} : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1 ∧ 0 < y.2) →
    p ^ ys.length ≤ pp ys
  | [], _ => by simp [pp]
  | (q, a) :: t, h => by
    have hq := h (q, a) (by simp)
    have ha : 0 < a := hq.2
    have hq1 : p ≤ q := hq.1
    have ih := tail_size t (fun y hy => h y (by simp [hy]))
    rw [pp_cons, List.length_cons, pow_succ']
    have h1 : p ≤ q ^ a := le_trans hq1 (Nat.le_self_pow (by omega) q)
    exact Nat.mul_le_mul h1 ih

private def F : ℕ × ℕ → (ℕ → Prop) → ℕ → Prop := fun x rest cutoff =>
  cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)

private lemma foldr_all : ∀ (ys : List (ℕ × ℕ)) (c : ℕ), ys.foldr F (fun _ => True) c →
    ∀ y ∈ ys, c ≤ y.1 ∧ 0 < y.2
  | [], _, _ => by simp
  | (q, a) :: t, c, h => by
    simp only [List.foldr_cons, F] at h
    obtain ⟨hc, _, _, _, ha, hr⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hc, ha⟩
    · have h2 := foldr_all t (q + 2) hr y hy
      have h3 := h2.1
      exact ⟨by omega, h2.2⟩

private def drops : List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [] => []
  | (p, e) :: t => ((p, e - 1) :: t) :: (drops t).map (fun g => (p, e) :: g)

private lemma drops_spec : ∀ (fs : List (ℕ × ℕ)), (∀ x ∈ fs, 0 < x.2) → ∀ g ∈ drops fs,
    g.map Prod.fst = fs.map Prod.fst ∧ ∃ x ∈ fs, pp g * x.1 = pp fs
  | [], _, g, hg => by simp [drops] at hg
  | (p, e) :: t, hpos, g, hg => by
    simp only [drops, List.mem_cons, List.mem_map] at hg
    have he : 0 < e := hpos (p, e) (by simp)
    rcases hg with rfl | ⟨g', hg', rfl⟩
    · refine ⟨by simp, (p, e), by simp, ?_⟩
      rw [pp_cons, pp_cons]
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; ring
    · obtain ⟨hmap, x, hx, hxe⟩ := drops_spec t (fun y hy => hpos y (by simp [hy])) g' hg'
      refine ⟨by simp [hmap], x, by simp [hx], ?_⟩
      rw [pp_cons, pp_cons, ← hxe]; ring

private def hasDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then false else if p % d = 0 then true else hasDiv p f (d + 2)

private lemma hasDiv_spec {p : ℕ} (hp : p.Prime) : ∀ f d, 2 ≤ d → hasDiv p f d = true → False
  | 0, d, _, h => by simp [hasDiv] at h
  | f + 1, d, hd, h => by
    simp only [hasDiv] at h
    by_cases h1 : p < d * d
    · rw [if_pos h1] at h; simp at h
    · rw [if_neg h1] at h
      by_cases h2 : p % d = 0
      · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h2
        rcases hp.eq_one_or_self_of_dvd d hdvd with h3 | h3
        · omega
        · have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
          omega
      · rw [if_neg h2] at h
        exact hasDiv_spec hp f (d + 2) (by omega) h

private def gcdL : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private def gcdM : ℕ := 9795170322499541715631254099103190523061986195294684111941302664484333158189935330925975824394741160798114779557718009574594764862607633364146141495426324511681365696202008969571005479130696817479735741878598360836121705033559258113830566567596244424494957446078594154339948437568719759669451984047452774875193203553016918293330341769600505817958950019952247532601649874771492996567334907402659237040290603945562955

private lemma gcdL_prod : gcdL.prod = gcdM := by decide +kernel

private lemma gcdL_le : ∀ l ∈ gcdL, 0 < l ∧ l ≤ 1000 := by decide +kernel

/-- composite test: trial division up to 1000, a gcd with the product of the odd primes below 1000 above -/
private def isComp (p : ℕ) : Bool := if 1000 < p then decide (1 < Nat.gcd gcdM p) else hasDiv p p 3

private lemma isComp_spec {p : ℕ} (hp : p.Prime) (h : isComp p = true) : False := by
  unfold isComp at h
  split_ifs at h with h1
  · have h2 : 1 < Nat.gcd gcdM p := of_decide_eq_true h
    rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right gcdM p) with h4 | h4
    · omega
    · have h5 : p ∣ gcdM := by
        have h6 := Nat.gcd_dvd_left gcdM p
        rwa [h4] at h6
      rw [← gcdL_prod] at h5
      obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hp)).mp h5
      have h6 := gcdL_le z hz
      have h7 := Nat.le_of_dvd h6.1 hdz
      omega
  · exact hasDiv_spec hp _ _ (by norm_num) h

private def nextOdd (m : ℕ) : ℕ := 2 * ((m + 1) / 2) + 1

private lemma ndvd_pp {fs : List (ℕ × ℕ)} {q : ℕ} (hq : q.Prime) (hfpr : ∀ x ∈ fs, x.1.Prime)
    (hlt : ∀ x ∈ fs, x.1 < q) : ¬ q ∣ pp fs := by
  intro hd
  unfold pp at hd
  obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hq)).mp hd
  obtain ⟨⟨r, e2⟩, hx, rfl⟩ := List.mem_map.mp hz
  have h1 := (Nat.prime_dvd_prime_iff_eq hq (hfpr (r, e2) hx)).mp (hq.dvd_of_dvd_pow hdz)
  have h2 := hlt (r, e2) hx
  simp only at h1 h2
  omega

private def decode : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 1
  | (p, e) :: t, c => p ^ (c % (e + 1)) * decode t (c / (e + 1))

private def descB : List ℕ → Bool
  | a :: b :: t => decide (b < a) && descB (b :: t)
  | _ => true

private lemma descB_pw : ∀ l : List ℕ, descB l = true → l.Pairwise (fun a b => b < a)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: t, h => by
    simp only [descB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := descB_pw (b :: t) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans (List.rel_of_pairwise_cons ih hx) h.1

private def witOK (N S : ℕ) (ds : List ℕ) : Bool :=
  descB ds && ds.all (fun d => decide (N % d = 0) && decide (d < N)) && decide (ds.sum + 2 * N = S)

private def leafF (fs : List (ℕ × ℕ)) (N S : ℕ) (ws : List (List ℕ)) : Option (List (List ℕ)) :=
  if S ≤ 2 * N then some ws
  else if (drops fs).any (fun g => decide (2 * pp g ≤ ps g)) then some ws
  else match ws with
    | [] => none
    | w :: ws' => if witOK N S (w.map (decode fs)) then some ws' else none

private abbrev Fn := List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (List ℕ) → Option (List (List ℕ))

private def Ext (fs : List (ℕ × ℕ)) (start U k : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), (U = 0 ∨ ∀ x ∈ ys.head?, x.1 < U) →
    ys.foldr F (fun _ => True) start → ys.length = k →
    (∀ x ∈ fs ++ ys, x.1.Prime) → (fs ++ ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ ys) < 10 ^ 21 → (pp (fs ++ ys)).Weird →
    (∀ d ∈ (pp (fs ++ ys)).properDivisors, d.Deficient) → False

private def Sound (g : Fn) (k : ℕ) : Prop :=
  ∀ fs N S start U ivs ws ws', g fs N S start U ivs ws = some ws' → N = pp fs → S = ps fs →
    (∀ x ∈ fs, 0 < x.2) → start % 2 = 1 → 3 ≤ start → ValidIvs N.divisors ivs → Ext fs start U k

private def leafG : Fn := fun fs N S _ _ _ ws => leafF fs N S ws

private lemma leaf_sound : Sound leafG 0 := by
  intro fs N S start U ivs ws ws' h hN hS hpos _ _ _ ys _ _ hlen hpr hpw hlt hW hD
  simp only [leafG] at h
  rcases ys with _ | ⟨y, ys⟩
  swap
  · simp at hlen
  simp only [List.append_nil] at hpr hpw hlt hW hD
  rw [← hN] at hW hD
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hpr x hx).pos)
  have hsig : ∑ d ∈ N.divisors, d = S := by rw [hN, hS]; exact sigma_pp fs hpr hpw
  have hab := two_lt_sigma hNpos hW
  simp only [leafF] at h
  by_cases h1 : S ≤ 2 * N
  · omega
  rw [if_neg h1] at h
  by_cases h2 : (drops fs).any (fun g => decide (2 * pp g ≤ ps g)) = true
  · obtain ⟨g, hg, hgc⟩ := List.any_eq_true.mp h2
    have hgc' : 2 * pp g ≤ ps g := of_decide_eq_true hgc
    obtain ⟨hmap, x, hx, hxe⟩ := drops_spec fs hpos g hg
    have hxp : x.1.Prime := hpr x hx
    have hgpr : ∀ y ∈ g, y.1.Prime := by
      intro y hy
      have h3 : y.1 ∈ g.map Prod.fst := List.mem_map_of_mem hy
      rw [hmap] at h3
      obtain ⟨z, hz, hzy⟩ := List.mem_map.mp h3
      rw [← hzy]; exact hpr z hz
    have hgpw : g.Pairwise (fun x y => x.1 < y.1) := by
      have h3 : (fs.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr hpw
      rw [← hmap] at h3
      exact List.pairwise_map.mp h3
    have hgσ := sigma_pp g hgpr hgpw
    have hgpos : 0 < pp g := pp_pos g (fun y hy => (hgpr y hy).pos)
    have hmem : pp g ∈ N.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨x.1, by rw [hN, ← hxe]⟩, ?_⟩
      rw [hN, ← hxe]
      have h4 := hxp.two_le
      have h5 : pp g * 2 ≤ pp g * x.1 := Nat.mul_le_mul_left _ h4
      omega
    have hdef : ∑ d ∈ (pp g).properDivisors, d < pp g := hD _ hmem
    have hsplit : ∑ d ∈ (pp g).divisors, d = (∑ d ∈ (pp g).properDivisors, d) + pp g := by
      rw [← Nat.insert_self_properDivisors hgpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  rw [if_neg h2] at h
  rcases ws with _ | ⟨w, ws''⟩
  · simp at h
  simp only at h
  by_cases h3 : witOK N S (w.map (decode fs)) = true
  · simp only [witOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
    obtain ⟨⟨hdesc, hall⟩, hsum⟩ := h3
    have hnd : (w.map (decode fs)).Nodup :=
      (descB_pw _ hdesc).imp (fun h => (Nat.ne_of_lt h).symm)
    have hT : (w.map (decode fs)).toFinset ⊆ N.properDivisors := by
      intro d hd
      rw [List.mem_toFinset] at hd
      have h4 := hall d hd
      try simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4.1, h4.2⟩
    have hTs : ∑ d ∈ (w.map (decode fs)).toFinset, d = (∑ d ∈ N.divisors, d) - 2 * N := by
      rw [List.sum_toFinset _ hnd, hsig, List.map_id']
      omega
    exact hW.2 (pseudoperfect_of_complement hNpos (by omega) hT hTs)
  · rw [if_neg h3] at h; simp at h

private def shiftIvs (ivs0 : List (ℕ × ℕ)) (p : ℕ) (iv2 : ℕ × ℕ) : List (ℕ × ℕ) :=
  (ivs0.filter (fun iv => decide (iv.1 + p ≤ iv.2 + 1))).map (fun iv => (iv.1 + p * iv2.1, iv.2 + p * iv2.2))

private def minkIvs (ivs0 : List (ℕ × ℕ)) (p : ℕ) (ivs2 : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (ivs2.filter (fun iv2 => decide (iv2.1 ≤ iv2.2))).foldl (fun out iv2 => mergeIvs out (shiftIvs ivs0 p iv2)) ivs0

private lemma validIvs_mink_one {A B C : Finset ℕ} {p a1 b1 a2 b2 : ℕ} (hp : 0 < p) (hw : a1 + p ≤ b1 + 1)
    (hA : ∀ t, a1 ≤ t → t ≤ b1 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (hB : ∀ t, a2 ≤ t → t ≤ b2 → ∃ T ⊆ B, ∑ d ∈ T, d = t) (hle : a2 ≤ b2)
    (hAC : A ⊆ C) (hBC : ∀ b ∈ B, p * b ∈ C) (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ p * b) :
    ∀ t, a1 + p * a2 ≤ t → t ≤ b1 + p * b2 → ∃ T ⊆ C, ∑ d ∈ T, d = t := by
  intro t h1 h2
  obtain ⟨x, y, hxy, hx1, hx2, hy1, hy2⟩ : ∃ x y, t = x + p * y ∧ a1 ≤ x ∧ x ≤ b1 ∧ a2 ≤ y ∧ y ≤ b2 := by
    have hdm := Nat.div_add_mod (t - a1) p
    have hmod := Nat.mod_lt (t - a1) hp
    have hc2 : p * a2 = a2 * p := Nat.mul_comm _ _
    by_cases hc : (t - a1) / p ≤ b2
    · refine ⟨a1 + (t - a1) % p, (t - a1) / p, by omega, by omega, by omega, ?_, hc⟩
      rw [Nat.le_div_iff_mul_le hp]
      omega
    · have hc' : (b2 + 1) * p ≤ t - a1 := (Nat.le_div_iff_mul_le hp).mp (by omega)
      have hc3 : (b2 + 1) * p = p * b2 + p := by ring
      exact ⟨t - p * b2, b2, by omega, by omega, by omega, hle, le_rfl⟩
  obtain ⟨T1, hT1, hs1⟩ := hA x hx1 hx2
  obtain ⟨T2, hT2, hs2⟩ := hB y hy1 hy2
  refine ⟨T1 ∪ T2.image (fun d => p * d), ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hAC (hT1 hz)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      exact hBC b (hT2 hb)
  · rw [Finset.sum_union, Finset.sum_image, ← Finset.mul_sum, hs1, hs2]
    · exact hxy.symm
    · intro u _ v _ huv
      exact Nat.eq_of_mul_eq_mul_left hp huv
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨b, hb, hbz⟩ := Finset.mem_image.mp hz2
      exact hdisj z (hT1 hz1) b (hT2 hb) hbz.symm

private lemma validIvs_mink {A B C : Finset ℕ} {p : ℕ} (hp : 0 < p) (hAC : A ⊆ C)
    (hBC : ∀ b ∈ B, p * b ∈ C) (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ p * b) {ivs0 ivs2 : List (ℕ × ℕ)}
    (hA : ValidIvs A ivs0) (hB : ValidIvs B ivs2) : ValidIvs C (minkIvs ivs0 p ivs2) := by
  unfold minkIvs
  have key : ∀ (l acc : List (ℕ × ℕ)), (∀ iv2 ∈ l, iv2.1 ≤ iv2.2 ∧ iv2 ∈ ivs2) → ValidIvs C acc →
      ValidIvs C (l.foldl (fun out iv2 => mergeIvs out (shiftIvs ivs0 p iv2)) acc) := by
    intro l
    induction l with
    | nil => intro acc _ h; exact h
    | cons iv2 l ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      apply validIvs_mergeIvs hacc
      obtain ⟨hle, hmem⟩ := hl iv2 (by simp)
      intro j hj t ht1 ht2
      simp only [shiftIvs, List.mem_map, List.mem_filter, decide_eq_true_eq] at hj
      obtain ⟨iv, ⟨hiv, hw⟩, rfl⟩ := hj
      exact validIvs_mink_one hp hw (hA iv hiv) (hB iv2 hmem) hle hAC hBC hdisj t ht1 ht2
  exact key _ ivs0 (fun x hx => by
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨hx.2, hx.1⟩) (validIvs_sub hAC hA)

private lemma validIvs_step {N p e : ℕ} {ivs cur : List (ℕ × ℕ)} (hpP : p.Prime) (hndvd : ¬ p ∣ N)
    (hN0 : N ≠ 0) (hv : ValidIvs N.divisors ivs) (hc : ValidIvs (N * p ^ e).divisors cur) :
    ValidIvs (N * p ^ (e + 1)).divisors (minkIvs ivs p cur) := by
  have hne : N * p ^ (e + 1) ≠ 0 := mul_ne_zero hN0 (pow_ne_zero _ hpP.ne_zero)
  apply validIvs_mink hpP.pos _ _ _ hv hc
  · exact Nat.divisors_subset_of_dvd hne (dvd_mul_right N _)
  · intro b hb
    rw [Nat.mem_divisors] at hb ⊢
    refine ⟨?_, hne⟩
    have h1 : N * p ^ (e + 1) = p * (N * p ^ e) := by ring
    rw [h1]
    exact Nat.mul_dvd_mul_left p hb.1
  · intro a ha b _ hab
    apply hndvd
    exact (Dvd.intro b hab.symm).trans (Nat.dvd_of_mem_divisors ha)

private def loopE (g : Fn) (fs : List (ℕ × ℕ)) (N S k p : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (ℕ × ℕ) → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _, _ => none
  | f + 1, e, cur, ws =>
    if 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k then some ws
    else match g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 (minkIvs ivs p cur) ws with
      | none => none
      | some ws' => loopE g fs N S k p ivs f (e + 1) (minkIvs ivs p cur) ws'

private lemma loopE_sound {g : Fn} {k : ℕ} (hg : Sound g k) {fs : List (ℕ × ℕ)} {N S p : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hp : p % 2 = 1) (hp3 : 3 ≤ p)
    {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) :
    ∀ f e cur ws ws', 1 ≤ e → (p.Prime → ¬ p ∣ N → ValidIvs (N * p ^ (e - 1)).divisors cur) →
    loopE g fs N S k p ivs f e cur ws = some ws' →
    ∀ a ys, e ≤ a → ys.foldr F (fun _ => True) (p + 2) → ys.length = k →
    (∀ x ∈ fs ++ (p, a) :: ys, x.1.Prime) → (fs ++ (p, a) :: ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ (p, a) :: ys) < 10 ^ 21 → (pp (fs ++ (p, a) :: ys)).Weird →
    (∀ d ∈ (pp (fs ++ (p, a) :: ys)).properDivisors, d.Deficient) → False := by
  intro f
  induction f with
  | zero => intro e cur ws ws' _ _ h; simp [loopE] at h
  | succ f ih =>
    intro e cur ws ws' he hcur h a ys hea hF hlen hpr hpw hlt hW hD
    simp only [loopE] at h
    by_cases hbig : 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k
    · have h1 : (p + 2) ^ k ≤ pp ys := by
        have h0 := tail_size ys (fun y hy => foldr_all ys (p + 2) hF y hy)
        rwa [hlen] at h0
      have h2 : p ^ e ≤ p ^ a := Nat.pow_le_pow_right (by omega) hea
      have h3 : pp (fs ++ (p, a) :: ys) = N * (p ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
      have h4 : N * p ^ e * (p + 2) ^ k ≤ N * (p ^ a * pp ys) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h1)
      omega
    · rw [if_neg hbig] at h
      have hpP : p.Prime := hpr (p, a) (by simp)
      obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
      have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
      have hN0 : N ≠ 0 := (hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)).ne'
      have hndvd : ¬ p ∣ N := by
        intro hd
        rw [hN] at hd
        unfold pp at hd
        obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hpP)).mp hd
        obtain ⟨⟨q, e2⟩, hx, rfl⟩ := List.mem_map.mp hz
        have hxp := hfpr (q, e2) hx
        have h1 := (Nat.prime_dvd_prime_iff_eq hpP hxp).mp (hpP.dvd_of_dvd_pow hdz)
        have h2 := hcross (q, e2) hx (p, a) (by simp)
        simp only at h2 h1
        omega
      have hcur' : ValidIvs (N * p ^ e).divisors (minkIvs ivs p cur) := by
        obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
        exact validIvs_step hpP hndvd hN0 hv (by simpa using hcur hpP hndvd)
      cases hres : g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 (minkIvs ivs p cur) ws with
      | none => rw [hres] at h; simp at h
      | some ws'' =>
        rw [hres] at h
        simp only at h
        rcases Nat.eq_or_lt_of_le hea with rfl | hlt'
        · have hext := hg _ _ _ _ _ _ _ _ hres
            (by rw [pp_append, pp_cons, pp_nil, hN]; ring)
            (by rw [ps_append, ps_cons, ps_nil, hS]; ring)
            (by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hpos x hx
              · simp only [List.mem_singleton] at hx
                subst hx
                show 0 < e
                omega)
            (by omega) (by omega) hcur'
          have heq : fs ++ [(p, e)] ++ ys = fs ++ (p, e) :: ys := by simp
          have h5 := hext ys (Or.inl rfl) hF hlen
          rw [heq] at h5
          exact h5 hpr hpw hlt hW hD
        · exact ih (e + 1) (minkIvs ivs p cur) ws'' ws' (by omega) (fun _ _ => by simpa using hcur') h a ys hlt' hF hlen hpr hpw hlt hW hD

private lemma cut_core {fs ys : List (ℕ × ℕ)} {N S q a : ℕ} (hN : N = pp fs) (hS : S = ps fs)
    (ha : 0 < a) (hys : 2 ≤ pp ys)
    (hpr : ∀ x ∈ fs ++ (q, a) :: ys, x.1.Prime) (hpw : (fs ++ (q, a) :: ys).Pairwise (fun x y => x.1 < y.1))
    (hD : ∀ d ∈ (pp (fs ++ (q, a) :: ys)).properDivisors, d.Deficient)
    (hNS : S < 2 * N) (hqD : q * (2 * N - S) ≤ S) : False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∑ d ∈ (N * q).divisors, d = S * sigmaPE q 1 := by
    have h1 := sigma_pp (fs ++ [(q, 1)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one, pow_one] at h1
    exact h1
  have hs1 : sigmaPE q 1 = 1 + q := by simp [sigmaPE]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hq2 := hqp.two_le
  have hn : pp (fs ++ (q, a) :: ys) = N * (q ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
  have hqa : q ≤ q ^ a := Nat.le_self_pow ha.ne' q
  have hmem : N * q ∈ (pp (fs ++ (q, a) :: ys)).properDivisors := by
    rw [hn, Nat.mem_properDivisors]
    refine ⟨Nat.mul_dvd_mul_left N (Dvd.dvd.mul_right (dvd_pow_self q ha.ne') _), ?_⟩
    apply Nat.mul_lt_mul_of_pos_left _ hNpos
    have h3 : q ^ a * 2 ≤ q ^ a * pp ys := Nat.mul_le_mul_left _ hys
    omega
  have hdef : ∑ d ∈ (N * q).properDivisors, d < N * q := hD _ hmem
  have hcpos : 0 < N * q := Nat.mul_pos hNpos (by omega)
  have hsplit : ∑ d ∈ (N * q).divisors, d = (∑ d ∈ (N * q).properDivisors, d) + N * q := by
    rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  rw [hsig, hs1] at hsplit
  have e1 : S * (1 + q) = S + q * S := by ring
  have e2 : 2 * (N * q) = q * (2 * N - S) + q * S := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hNS.le]; ring
  omega

private def loopP (g : Fn) (fs : List (ℕ × ℕ)) (N S k U : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨ 10 ^ 21 ≤ N * p ^ (k + 1) then
      some ws
    else if 0 < k ∧ S < 2 * N ∧ p * (2 * N - S) ≤ S then
      loopP g fs N S k U ivs f (nextOdd (S / (2 * N - S))) ws
    else if isComp p then loopP g fs N S k U ivs f (p + 2) ws
    else match loopE g fs N S k p ivs 64 1 ivs ws with
      | none => none
      | some ws' => loopP g fs N S k U ivs f (p + 2) ws'

private lemma loopP_sound {g : Fn} {k : ℕ} (hg : Sound g k) {fs : List (ℕ × ℕ)} {N S U : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2)
    {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) :
    ∀ f p ws ws', p % 2 = 1 → 3 ≤ p → loopP g fs N S k U ivs f p ws = some ws' → Ext fs p U (k + 1) := by
  intro f
  induction f with
  | zero => intro p ws ws' _ _ h; simp [loopP] at h
  | succ f ih =>
    intro p ws ws' hp hp3 h ys hU hF hlen hpr hpw hlt hW hD
    rcases ys with _ | ⟨⟨q, a⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k := by simpa using hlen
    have hF0 := hF
    simp only [List.foldr_cons, F] at hF0
    obtain ⟨hpq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
    simp only [loopP] at h
    have hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hpq, ha⟩
      · have h4 := foldr_all ys (q + 2) hF' y hy
        have h5 := h4.1
        exact ⟨by omega, h4.2⟩
    have hn : pp (fs ++ (q, a) :: ys) = N * pp ((q, a) :: ys) := by rw [pp_append, hN]
    by_cases hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨
        10 ^ 21 ≤ N * p ^ (k + 1)
    · rcases hstop with ⟨hU0, hUp⟩ | hcap | hsize
      · rcases hU with h0 | hU
        · exact hU0 h0
        · have h4 := hU (q, a) (by simp)
          simp only at h4 hpq
          omega
      · have hnpos : 0 < pp (fs ++ (q, a) :: ys) := pp_pos _ (fun x hx => (hpr x hx).pos)
        have hab := two_lt_sigma hnpos hW
        rw [sigma_pp _ hpr hpw, ps_append, ← hS, hn] at hab
        have hr := tail_ratio (p := p) (by omega) ((q, a) :: ys) (fun y hy => (hall y hy).1)
        rw [List.length_cons, hlen'] at hr
        have hpow : 0 < (p - 1) ^ (k + 1) := pow_pos (by omega) _
        have h4 : S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1) ≤
            2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by
          calc S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1)
              = S * (ps ((q, a) :: ys) * (p - 1) ^ (k + 1)) := by ring
            _ ≤ S * (pp ((q, a) :: ys) * p ^ (k + 1)) := Nat.mul_le_mul_left _ hr
            _ = (S * p ^ (k + 1)) * pp ((q, a) :: ys) := by ring
            _ ≤ (2 * N * (p - 1) ^ (k + 1)) * pp ((q, a) :: ys) := Nat.mul_le_mul_right _ hcap
            _ = 2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by ring
        have h5 := Nat.le_of_mul_le_mul_right h4 hpow
        omega
      · have h1 := tail_size ((q, a) :: ys) hall
        rw [List.length_cons, hlen'] at h1
        have h4 : N * p ^ (k + 1) ≤ N * pp ((q, a) :: ys) := Nat.mul_le_mul_left _ h1
        omega
    · rw [if_neg hstop] at h
      try simp only at hpq h2q hqp hqodd ha
      have hcase : q = p ∨ p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
      have hF2 : p + 2 ≤ q → ((q, a) :: ys).foldr F (fun _ => True) (p + 2) := by
        intro h2
        simp only [List.foldr_cons, F]
        exact ⟨h2, h2q, hqp, hqodd, ha, hF'⟩
      by_cases hcut : 0 < k ∧ S < 2 * N ∧ p * (2 * N - S) ≤ S
      · rw [if_pos hcut] at h
        obtain ⟨hk, hNS, hpD⟩ := hcut
        have hD0 : 0 < 2 * N - S := by omega
        have hmp : p ≤ S / (2 * N - S) := (Nat.le_div_iff_mul_le hD0).mpr hpD
        by_cases hqm : q ≤ S / (2 * N - S)
        · have hqD : q * (2 * N - S) ≤ S :=
            le_trans (Nat.mul_le_mul_right _ hqm) (Nat.div_mul_le_self _ _)
          have hys : 2 ≤ pp ys := by
            have h1 := tail_size ys (fun y hy => foldr_all ys (q + 2) hF' y hy)
            rw [hlen'] at h1
            have h2 : q + 2 ≤ (q + 2) ^ k := Nat.le_self_pow hk.ne' _
            omega
          exact cut_core hN hS ha hys hpr hpw hD hNS hqD
        · have hle : nextOdd (S / (2 * N - S)) ≤ q := by
            unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega
          exact ih _ ws ws' (by unfold nextOdd; omega) (by unfold nextOdd; omega) h ((q, a) :: ys) hU
            (by simp only [List.foldr_cons, F]; exact ⟨hle, h2q, hqp, hqodd, ha, hF'⟩) hlen hpr hpw hlt hW hD
      rw [if_neg hcut] at h
      by_cases hd : isComp p = true
      · rw [if_pos hd] at h
        rcases hcase with rfl | h2
        · exact isComp_spec hqp hd
        · exact ih (p + 2) ws ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr hpw
            hlt hW hD
      · rw [if_neg hd] at h
        cases hres : loopE g fs N S k p ivs 64 1 ivs ws with
        | none => rw [hres] at h; simp at h
        | some ws'' =>
          rw [hres] at h
          simp only at h
          rcases hcase with rfl | h2
          · exact loopE_sound hg hN hS hpos hp hp3 hv 64 1 ivs ws ws'' le_rfl (fun _ _ => by simpa using hv) hres a ys ha hF' hlen' hpr
              hpw hlt hW hD
          · exact ih (p + 2) ws'' ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr
              hpw hlt hW hD

/- Part 2c: the last prime in closed form (s169): prune, interval jumps and the exponent walk -/

private lemma stop_false {fs : List (ℕ × ℕ)} {N S U k p q a : ℕ} {ys : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hp3 : 3 ≤ p)
    (hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2) (hlen' : ys.length = k)
    (hU : U = 0 ∨ ∀ x ∈ ((q, a) :: ys).head?, x.1 < U)
    (hpr : ∀ x ∈ fs ++ (q, a) :: ys, x.1.Prime) (hpw : (fs ++ (q, a) :: ys).Pairwise (fun x y => x.1 < y.1))
    (hlt : pp (fs ++ (q, a) :: ys) < 10 ^ 21) (hW : (pp (fs ++ (q, a) :: ys)).Weird)
    (hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨
      10 ^ 21 ≤ N * p ^ (k + 1)) : False := by
  have hpq : p ≤ q := (hall (q, a) (by simp)).1
  have hn : pp (fs ++ (q, a) :: ys) = N * pp ((q, a) :: ys) := by rw [pp_append, hN]
  rcases hstop with ⟨hU0, hUp⟩ | hcap | hsize
  · rcases hU with h0 | hU
    · exact hU0 h0
    · have h4 := hU (q, a) (by simp)
      simp only at h4
      omega
  · have hnpos : 0 < pp (fs ++ (q, a) :: ys) := pp_pos _ (fun x hx => (hpr x hx).pos)
    have hab := two_lt_sigma hnpos hW
    rw [sigma_pp _ hpr hpw, ps_append, ← hS, hn] at hab
    have hr := tail_ratio (p := p) (by omega) ((q, a) :: ys) (fun y hy => (hall y hy).1)
    rw [List.length_cons, hlen'] at hr
    have hpow : 0 < (p - 1) ^ (k + 1) := pow_pos (by omega) _
    have h4 : S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1) ≤
        2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by
      calc S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1)
          = S * (ps ((q, a) :: ys) * (p - 1) ^ (k + 1)) := by ring
        _ ≤ S * (pp ((q, a) :: ys) * p ^ (k + 1)) := Nat.mul_le_mul_left _ hr
        _ = (S * p ^ (k + 1)) * pp ((q, a) :: ys) := by ring
        _ ≤ (2 * N * (p - 1) ^ (k + 1)) * pp ((q, a) :: ys) := Nat.mul_le_mul_right _ hcap
        _ = 2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by ring
    have h5 := Nat.le_of_mul_le_mul_right h4 hpow
    omega
  · have h1 := tail_size ((q, a) :: ys) hall
    rw [List.length_cons, hlen'] at h1
    have h4 : N * p ^ (k + 1) ≤ N * pp ((q, a) :: ys) := Nat.mul_le_mul_left _ h1
    omega

private lemma prune_ext {fs : List (ℕ × ℕ)} {N S start U k : ℕ} (hN : N = pp fs) (hS : S = ps fs)
    (hNS : 2 * N ≤ S) : Ext fs start U (k + 1) := by
  intro ys _ hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨_, h2q, _, _, ha, _⟩ := hF0
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  have hfpw : fs.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw).1
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hyspos : 0 < pp ys := pp_pos ys (fun x hx => (hpr x (by simp [hx])).pos)
  have hqa : q ≤ q ^ a := Nat.le_self_pow (by omega) q
  have hn : pp (fs ++ (q, a) :: ys) = N * (q ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
  have hm : 2 ≤ q ^ a * pp ys := by
    have : q ^ a ≤ q ^ a * pp ys := Nat.le_mul_of_pos_right _ hyspos
    omega
  have hmem : N ∈ (pp (fs ++ (q, a) :: ys)).properDivisors := by
    rw [hn, Nat.mem_properDivisors]
    refine ⟨dvd_mul_right N _, ?_⟩
    have : N * 2 ≤ N * (q ^ a * pp ys) := Nat.mul_le_mul_left _ hm
    omega
  have hdef : ∑ d ∈ N.properDivisors, d < N := hD N hmem
  have hsig : ∑ d ∈ N.divisors, d = S := by rw [hN, hS]; exact sigma_pp fs hfpr hfpw
  have hsplit : ∑ d ∈ N.divisors, d = (∑ d ∈ N.properDivisors, d) + N := by
    rw [← Nat.insert_self_properDivisors hNpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  omega

private def findLo : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | iv :: rest, x => if iv.1 ≤ x ∧ x ≤ iv.2 then some iv.1 else findLo rest x

private lemma findLo_spec : ∀ {ivs : List (ℕ × ℕ)} {x a : ℕ}, findLo ivs x = some a →
    ∃ b, (a, b) ∈ ivs ∧ a ≤ x ∧ x ≤ b
  | [], _, _, h => by simp [findLo] at h
  | iv :: rest, x, a, h => by
    simp only [findLo] at h
    split_ifs at h with h1
    · obtain rfl := Option.some_inj.mp h
      exact ⟨iv.2, by simp, h1.1, h1.2⟩
    · obtain ⟨b, hb, h2⟩ := findLo_spec h
      exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩

private def walk (q S : ℕ) (ivs : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, P, δ =>
    if 10 ^ 21 ≤ P * q then true
    else if q * δ ≤ S then covd ivs (S - q * δ)
    else walk q S ivs f (P * q) (q * δ - S)

private lemma lp_core {fs : List (ℕ × ℕ)} {N S q a : ℕ} {ivs : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hv : ValidIvs N.divisors ivs) (ha : 0 < a)
    (hpr : ∀ x ∈ fs ++ [(q, a)], x.1.Prime)
    (hpw : (fs ++ [(q, a)]).Pairwise (fun x y => x.1 < y.1))
    (hlt : pp (fs ++ [(q, a)]) < 10 ^ 21) (hW : (pp (fs ++ [(q, a)])).Weird)
    (hD : ∀ d ∈ (pp (fs ++ [(q, a)])).properDivisors, d.Deficient) :
    ∀ f P δ b, b < a → P = N * q ^ b → δ + S * sigmaPE q b = 2 * P →
      walk q S ivs f P δ = true → False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hq2 := hqp.two_le
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∀ c, ∑ d ∈ (N * q ^ c).divisors, d = S * sigmaPE q c := by
    intro c
    have h1 := sigma_pp (fs ++ [(q, c)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one] at h1
    exact h1
  have hn : pp (fs ++ [(q, a)]) = N * q ^ a := by rw [pp_append, pp_cons, pp_nil, ← hN, mul_one]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  rw [hn] at hlt hW hD
  have hnpos : 0 < N * q ^ a := Nat.mul_pos hNpos (pow_pos (by omega) a)
  have hab0 := two_lt_sigma hnpos hW
  have hab : 2 * (N * q ^ a) < S * sigmaPE q a := by rw [← hsig a]; exact hab0
  have hdef : ∀ c, c < a → S * sigmaPE q c < 2 * (N * q ^ c) := by
    intro c hc
    have hmem : N * q ^ c ∈ (N * q ^ a).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.mul_dvd_mul_left N (Nat.pow_dvd_pow q hc.le), ?_⟩
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq2 hc) hNpos
    have h1 : ∑ d ∈ (N * q ^ c).properDivisors, d < N * q ^ c := hD _ hmem
    have hcpos : 0 < N * q ^ c := Nat.mul_pos hNpos (pow_pos (by omega) c)
    have hsplit : ∑ d ∈ (N * q ^ c).divisors, d = (∑ d ∈ (N * q ^ c).properDivisors, d) + N * q ^ c := by
      rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [hsig c] at hsplit
    omega
  have hcovF : ∀ x, (∃ T ⊆ N.divisors, ∑ d ∈ T, d = x) →
      S * sigmaPE q a = 2 * (N * q ^ a) + x → False := by
    intro x ⟨T, hT, hTs⟩ heq
    apply hW.2
    refine pseudoperfect_of_complement hnpos hab0 (T := T) ?_ ?_
    · intro d hd
      have hdN := Nat.mem_divisors.mp (hT hd)
      rw [Nat.mem_properDivisors]
      refine ⟨Dvd.dvd.mul_right hdN.1 _, ?_⟩
      have hle := Nat.le_of_dvd hNpos hdN.1
      have : N < N * q ^ a := lt_mul_of_one_lt_right hNpos (Nat.one_lt_pow ha.ne' (by omega))
      omega
    · rw [hsig a, hTs]; omega
  have hstep : ∀ P δ b, b < a → P = N * q ^ b → δ + S * sigmaPE q b = 2 * P → q * δ ≤ S →
      (∃ T ⊆ N.divisors, ∑ d ∈ T, d = S - q * δ) → False := by
    intro P δ b hb hP hδ hle hc
    have hs1 : S * sigmaPE q (b + 1) = q * (S * sigmaPE q b) + S := by rw [sigmaPE_succ_eq]; ring
    have hm : q * δ + q * (S * sigmaPE q b) = 2 * (P * q) := by rw [← mul_add, hδ]; ring
    have hEq : S * sigmaPE q (b + 1) = 2 * (P * q) + (S - q * δ) := by rw [hs1]; omega
    have hPq : P * q = N * q ^ (b + 1) := by rw [hP, pow_succ, mul_assoc]
    rw [hPq] at hEq
    rcases Nat.lt_or_ge (b + 1) a with hlt' | hge
    · have := hdef (b + 1) hlt'
      omega
    · have hb1 : b + 1 = a := by omega
      subst hb1
      exact hcovF _ hc hEq
  intro f
  induction f with
  | zero => intro P δ b _ _ _ h; simp [walk] at h
  | succ f ih =>
    intro P δ b hb hP hδ h
    simp only [walk] at h
    have hPq : P * q = N * q ^ (b + 1) := by rw [hP, pow_succ, mul_assoc]
    split_ifs at h with h1 h2
    · have : N * q ^ (b + 1) ≤ N * q ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)
      omega
    · exact hstep P δ b hb hP hδ h2 (covd_spec hv h)
    · have hs1 : S * sigmaPE q (b + 1) = q * (S * sigmaPE q b) + S := by rw [sigmaPE_succ_eq]; ring
      have hm : q * δ + q * (S * sigmaPE q b) = 2 * (P * q) := by rw [← mul_add, hδ]; ring
      have hb1 : b + 1 < a := by
        by_contra hc
        have hba : b + 1 = a := by omega
        subst hba
        rw [hs1] at hab
        rw [hPq] at hm
        omega
      refine ih (P * q) (q * δ - S) (b + 1) hb1 hPq ?_ h
      rw [hs1]; omega

/-- the r-range closed by a pair of intervals: N r is pseudoperfect when S - r (2N - S) = t1 + r t2 -/
private def pairHi (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : ℕ :=
  if iv2.1 ≤ iv2.2 ∧ iv1.1 + p ≤ iv1.2 + 1 ∧ p * (2 * N - S + iv2.1) + iv1.1 ≤ S ∧
      S ≤ iv1.2 + p * (2 * N - S + iv2.2) then
    min ((S - iv1.1) / (2 * N - S + iv2.1)) (iv1.2 + 1 - iv1.1)
  else 0

private def pairHiB (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : ℕ :=
  bif Nat.ble (iv1.1 + p) (iv1.2 + 1) && Nat.ble iv2.1 iv2.2 && Nat.ble (p * (2 * N - S + iv2.1) + iv1.1) S &&
      Nat.ble S (iv1.2 + p * (2 * N - S + iv2.2)) then
    (bif Nat.ble ((S - iv1.1) / (2 * N - S + iv2.1)) (iv1.2 + 1 - iv1.1) then (S - iv1.1) / (2 * N - S + iv2.1) else iv1.2 + 1 - iv1.1)
  else 0

private lemma pairHiB_eq (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : pairHiB N S p iv1 iv2 = pairHi N S p iv1 iv2 := by
  unfold pairHiB pairHi
  by_cases h1 : iv1.1 + p ≤ iv1.2 + 1 <;> by_cases h2 : iv2.1 ≤ iv2.2 <;>
    by_cases h3 : p * (2 * N - S + iv2.1) + iv1.1 ≤ S <;> by_cases h4 : S ≤ iv1.2 + p * (2 * N - S + iv2.2) <;>
    simp [h1, h2, h3, h4, Nat.ble_eq, Nat.min_def, Bool.cond_eq_ite]

private def maxOver (f : ℕ × ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => maxOver f xs (bif Nat.ble acc (f x) then f x else acc)

private lemma maxOver_spec (f : ℕ × ℕ → ℕ) :
    ∀ l acc, maxOver f l acc = acc ∨ ∃ x ∈ l, maxOver f l acc = f x
  | [], acc => Or.inl rfl
  | x :: xs, acc => by
    rcases maxOver_spec f xs (bif Nat.ble acc (f x) then f x else acc) with h | ⟨y, hy, h⟩
    · simp only [maxOver]
      rw [h]
      cases Nat.ble acc (f x)
      · left; rfl
      · right; exact ⟨x, by simp, rfl⟩
    · right
      exact ⟨y, List.mem_cons_of_mem _ hy, by simp only [maxOver]; exact h⟩

private def bestHi (N S p : ℕ) (ivs : List (ℕ × ℕ)) : ℕ :=
  maxOver (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0

private lemma bestHi_spec {N S p : ℕ} {ivs : List (ℕ × ℕ)} (h : 0 < bestHi N S p ivs) :
    ∃ iv1 ∈ ivs, ∃ iv2 ∈ ivs, pairHi N S p iv1 iv2 = bestHi N S p ivs := by
  unfold bestHi at h ⊢
  rcases maxOver_spec (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0 with h1 | ⟨iv1, h1m', h1⟩
  · rw [h1] at h; omega
  have h1m : iv1 ∈ ivs := (List.mem_filter.mp h1m').1
  have h1' : maxOver (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0 =
      maxOver (pairHiB N S p iv1) ivs 0 := h1
  rw [h1'] at h ⊢
  rcases maxOver_spec (pairHiB N S p iv1) ivs 0 with h2 | ⟨iv2, h2m, h2⟩
  · rw [h2] at h; omega
  exact ⟨iv1, h1m, iv2, h2m, by rw [h2, pairHiB_eq]⟩

private lemma pair_T {N q x : ℕ} {ivs : List (ℕ × ℕ)} {iv1 iv2 : ℕ × ℕ} (hv : ValidIvs N.divisors ivs)
    (h1 : iv1 ∈ ivs) (h2 : iv2 ∈ ivs) (hqP : q.Prime) (hndvd : ¬ q ∣ N) (hN0 : N ≠ 0)
    (hw : iv1.1 + q ≤ iv1.2 + 1) (hle : iv2.1 ≤ iv2.2) (hx1 : iv1.1 + q * iv2.1 ≤ x)
    (hx2 : x ≤ iv1.2 + q * iv2.2) : ∃ T ⊆ (N * q).divisors, ∑ d ∈ T, d = x := by
  have hne : N * q ≠ 0 := mul_ne_zero hN0 hqP.ne_zero
  refine validIvs_mink_one hqP.pos hw (hv iv1 h1) (hv iv2 h2) hle
    (Nat.divisors_subset_of_dvd hne (dvd_mul_right N q)) ?_ ?_ x hx1 hx2
  · intro b hb
    rw [Nat.mem_divisors] at hb ⊢
    refine ⟨?_, hne⟩
    rw [mul_comm N q]
    exact Nat.mul_dvd_mul_left q hb.1
  · intro a ha b _ hab
    apply hndvd
    exact (Dvd.intro b hab.symm).trans (Nat.dvd_of_mem_divisors ha)

private lemma pair_close {fs : List (ℕ × ℕ)} {N S q a : ℕ} (hN : N = pp fs) (hS : S = ps fs) (ha : 0 < a)
    (hpr : ∀ x ∈ fs ++ [(q, a)], x.1.Prime)
    (hpw : (fs ++ [(q, a)]).Pairwise (fun x y => x.1 < y.1))
    (hW : (pp (fs ++ [(q, a)])).Weird)
    (hD : ∀ d ∈ (pp (fs ++ [(q, a)])).properDivisors, d.Deficient) (hNS : S < 2 * N)
    (hqD : q * (2 * N - S) ≤ S)
    (hT : ∃ T ⊆ (N * q).divisors, ∑ d ∈ T, d = S - q * (2 * N - S)) : False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∑ d ∈ (N * q).divisors, d = S * sigmaPE q 1 := by
    have h1 := sigma_pp (fs ++ [(q, 1)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one, pow_one] at h1
    exact h1
  have hs1 : sigmaPE q 1 = 1 + q := by simp [sigmaPE]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hq2 := hqp.two_le
  have hcpos : 0 < N * q := Nat.mul_pos hNpos (by omega)
  have e1 : S * (1 + q) = S + q * S := by ring
  have e2 : 2 * (N * q) = q * (2 * N - S) + q * S := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hNS.le]; ring
  have e3 : N * 2 ≤ N * q := Nat.mul_le_mul_left N hq2
  have hn : pp (fs ++ [(q, a)]) = N * q ^ a := by rw [pp_append, pp_cons, pp_nil, ← hN, mul_one]
  rw [hn] at hW hD
  rcases Nat.lt_or_ge 1 a with ha2 | ha1
  · have hmem : N * q ∈ (N * q ^ a).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.mul_dvd_mul_left N (dvd_pow_self q ha.ne'), ?_⟩
      apply Nat.mul_lt_mul_of_pos_left _ hNpos
      calc q = q ^ 1 := (pow_one q).symm
        _ < q ^ a := Nat.pow_lt_pow_right hq2 ha2
    have hdef : ∑ d ∈ (N * q).properDivisors, d < N * q := hD _ hmem
    have hsplit : ∑ d ∈ (N * q).divisors, d = (∑ d ∈ (N * q).properDivisors, d) + N * q := by
      rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [hsig, hs1] at hsplit
    omega
  · obtain rfl : a = 1 := by omega
    rw [pow_one] at hW hD
    obtain ⟨T, hT, hTs⟩ := hT
    have hab0 := two_lt_sigma hcpos hW
    apply hW.2
    refine pseudoperfect_of_complement hcpos hab0 (T := T) ?_ ?_
    · intro d hd
      have hdN := hT hd
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.dvd_of_mem_divisors hdN, ?_⟩
      have hle := Nat.le_of_dvd hcpos (Nat.dvd_of_mem_divisors hdN)
      rcases Nat.lt_or_ge d (N * q) with h5 | h5
      · exact h5
      · have h6 : d ≤ ∑ x ∈ T, x := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
        omega
    · rw [hsig, hs1, hTs]; omega

private def lpLoop (fs : List (ℕ × ℕ)) (N S U : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (0 + 1) ≤ 2 * N * (p - 1) ^ (0 + 1) ∨ 10 ^ 21 ≤ N * p ^ (0 + 1) then
      some ws
    else if p ≤ bestHi N S p ivs then lpLoop fs N S U ivs f (nextOdd (bestHi N S p ivs)) ws
    else match (if p * (2 * N - S) ≤ S then findLo ivs (S - p * (2 * N - S)) else none) with
      | some a => lpLoop fs N S U ivs f (nextOdd ((S - a) / (2 * N - S))) ws
      | none =>
        if walk p S ivs 64 N (2 * N - S) then lpLoop fs N S U ivs f (p + 2) ws
        else if isComp p then lpLoop fs N S U ivs f (p + 2) ws
        else match loopE leafG fs N S 0 p ivs 64 1 ivs ws with
          | none => none
          | some ws' => lpLoop fs N S U ivs f (p + 2) ws'

private lemma lpLoop_sound {fs : List (ℕ × ℕ)} {N S U : ℕ} {ivs : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hNS : S < 2 * N)
    (hv : ValidIvs N.divisors ivs) :
    ∀ f p ws ws', p % 2 = 1 → 3 ≤ p → lpLoop fs N S U ivs f p ws = some ws' → Ext fs p U 1 := by
  intro f
  induction f with
  | zero => intro p ws ws' _ _ h; simp [lpLoop] at h
  | succ f ih =>
    intro p ws ws' hp hp3 h ys hU hF hlen hpr hpw hlt hW hD
    rcases ys with _ | ⟨⟨q, a⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = 0 := by simpa using hlen
    have hF0 := hF
    simp only [List.foldr_cons, F] at hF0
    obtain ⟨hpq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
    have hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hpq, ha⟩
      · have h4 := foldr_all ys (q + 2) hF' y hy
        have h5 := h4.1
        exact ⟨by omega, h4.2⟩
    simp only [lpLoop] at h
    by_cases hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (0 + 1) ≤ 2 * N * (p - 1) ^ (0 + 1) ∨
        10 ^ 21 ≤ N * p ^ (0 + 1)
    · exact stop_false hN hS hp3 hall hlen' hU hpr hpw hlt hW hstop
    rw [if_neg hstop] at h
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero hlen'
    try simp only at hpq h2q hqp hqodd ha
    have hcase : q = p ∨ p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    have hcore := lp_core hN hS hv ha hpr hpw hlt hW hD
    have hrec : ∀ p', p' % 2 = 1 → 3 ≤ p' → p' ≤ q → ∀ ws1 ws1',
        lpLoop fs N S U ivs f p' ws1 = some ws1' → False := by
      intro p' hp' hp3' hle ws1 ws1' h1
      exact ih p' ws1 ws1' hp' hp3' h1 [(q, a)] hU
        (by simp only [List.foldr_cons, List.foldr_nil, F]; exact ⟨hle, h2q, hqp, hqodd, ha, trivial⟩)
        hlen hpr hpw hlt hW hD
    have hD0 : 0 < 2 * N - S := by omega
    have hw0 : ∀ f', walk q S ivs f' N (2 * N - S) = true → False := fun f' hw =>
      hcore f' N (2 * N - S) 0 ha (by simp) (by simp only [sigmaPE]; omega) hw
    by_cases hbh : p ≤ bestHi N S p ivs
    · rw [if_pos hbh] at h
      obtain ⟨iv1, h1m, iv2, h2m, heq⟩ := bestHi_spec (N := N) (S := S) (p := p) (ivs := ivs) (by omega)
      by_cases hqh : q ≤ bestHi N S p ivs
      · rw [← heq] at hqh hbh
        unfold pairHi at hqh hbh
        split_ifs at hqh hbh with hc
        · obtain ⟨hle2, _, _, hhi⟩ := hc
          have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
          have hqP : q.Prime := hpr (q, a) (by simp)
          have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
          have hndvd : ¬ q ∣ N := by
            rw [hN]
            apply ndvd_pp hqP hfpr
            intro x hx
            exact (List.pairwise_append.mp hpw).2.2 x hx (q, a) (by simp)
          have hm1 : q ≤ (S - iv1.1) / (2 * N - S + iv2.1) := le_trans hqh (min_le_left _ _)
          have hm2 : q ≤ iv1.2 + 1 - iv1.1 := le_trans hqh (min_le_right _ _)
          have hA : q * (2 * N - S + iv2.1) ≤ S - iv1.1 := (Nat.le_div_iff_mul_le (by omega)).mp hm1
          have hB : p * (2 * N - S + iv2.2) ≤ q * (2 * N - S + iv2.2) := Nat.mul_le_mul_right _ hpq
          have hexp1 : q * (2 * N - S + iv2.1) = q * (2 * N - S) + q * iv2.1 := by ring
          have hexp2 : q * (2 * N - S + iv2.2) = q * (2 * N - S) + q * iv2.2 := by ring
          have hqD : q * (2 * N - S) ≤ S := by omega
          have hTx := pair_T (x := S - q * (2 * N - S)) hv h1m h2m hqP hndvd hNpos.ne' (by omega) hle2
            (by omega) (by omega)
          exact pair_close hN hS ha hpr hpw hW hD hNS hqD hTx
        · omega
      · exact hrec _ (by unfold nextOdd; omega) (by unfold nextOdd; omega)
          (by unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega) ws ws' h
    rw [if_neg hbh] at h
    cases hfl : (if p * (2 * N - S) ≤ S then findLo ivs (S - p * (2 * N - S)) else none) with
    | some a0 =>
      rw [hfl] at h
      simp only at h
      by_cases hpD : p * (2 * N - S) ≤ S
      swap
      · rw [if_neg hpD] at hfl; simp at hfl
      rw [if_pos hpD] at hfl
      obtain ⟨b0, hmem, h1, h2⟩ := findLo_spec hfl
      have hmp : p ≤ (S - a0) / (2 * N - S) := (Nat.le_div_iff_mul_le hD0).mpr (by omega)
      by_cases hqm : q ≤ (S - a0) / (2 * N - S)
      · have hqD : q * (2 * N - S) ≤ S - a0 :=
          le_trans (Nat.mul_le_mul_right _ hqm) (Nat.div_mul_le_self _ _)
        have hpq' : p * (2 * N - S) ≤ q * (2 * N - S) := Nat.mul_le_mul_right _ hpq
        have hcv : covd ivs (S - q * (2 * N - S)) = true := List.any_eq_true.mpr
          ⟨(a0, b0), hmem, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        apply hw0 1
        simp only [walk]
        split_ifs with h3 h4
        · rfl
        · exact hcv
        · omega
      · exact hrec _ (by unfold nextOdd; omega) (by unfold nextOdd; omega)
          (by unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega) ws ws' h
    | none =>
      rw [hfl] at h
      simp only at h
      by_cases hw : walk p S ivs 64 N (2 * N - S) = true
      · rw [if_pos hw] at h
        rcases hcase with rfl | h2
        · exact hw0 64 hw
        · exact hrec (p + 2) (by omega) (by omega) h2 ws ws' h
      · rw [if_neg hw] at h
        by_cases hd : isComp p = true
        · rw [if_pos hd] at h
          rcases hcase with rfl | h2
          · exact isComp_spec hqp hd
          · exact hrec (p + 2) (by omega) (by omega) h2 ws ws' h
        · rw [if_neg hd] at h
          cases hres : loopE leafG fs N S 0 p ivs 64 1 ivs ws with
          | none => rw [hres] at h; simp at h
          | some ws'' =>
            rw [hres] at h
            simp only at h
            rcases hcase with rfl | h2
            · exact loopE_sound leaf_sound hN hS hpos hp hp3 hv 64 1 ivs ws ws'' le_rfl (fun _ _ => by simpa using hv) hres a [] ha trivial
                rfl hpr hpw hlt hW hD
            · exact hrec (p + 2) (by omega) (by omega) h2 ws'' ws' h

private def go : ℕ → Fn
  | 0 => leafG
  | 1 => fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else lpLoop fs N S U ivs 100000 start ws
  | k + 2 => fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else loopP (go (k + 1)) fs N S (k + 1) U ivs 100000 start ws

private lemma go_sound : ∀ k, Sound (go k) k
  | 0 => leaf_sound
  | 1 => by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    simp only [go] at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact lpLoop_sound hN hS hpos (by omega) hv 100000 start ws ws' hodd h3 h
  | k + 2 => by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    simp only [go] at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact loopP_sound (go_sound (k + 1)) hN hS hpos hv 100000 start ws ws' hodd h3 h

private lemma run_sound {k : ℕ} {fs : List (ℕ × ℕ)} {N S start U : ℕ} {dl : List ℕ}
    {ws : List (List ℕ)} {ivs : List (ℕ × ℕ)} (h : (go k fs N S start U ivs ws).isSome = true)
    (hI : subsetSumIvs dl = ivs) (hdl : nodupBool dl = true) (hdv : dl.all (fun d => decide (N % d = 0)) = true)
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hodd : start % 2 = 1)
    (h3 : 3 ≤ start) (hN0 : 0 < N) : Ext fs start U k := by
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  have hv : ValidIvs N.divisors ivs := by
    rw [← hI]
    refine validIvs_sub ?_ (validIvs_subsetSumIvs dl (nodup_of_nodupBool hdl))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hN0.ne'⟩
  exact go_sound k fs N S start U _ ws ws' h' hN hS hpos hodd h3 hv

theorem ext_split {fs : List (ℕ × ℕ)} {s m U k : ℕ} (h1 : Ext fs s m k) (h2 : Ext fs m U k) :
    Ext fs s U k := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨y, ys⟩
  · exact h1 [] (Or.inr (by simp)) hF hlen hpr hpw hlt hW hD
  · by_cases hy : y.1 < m
    · exact h1 (y :: ys) (Or.inr (by simpa using hy)) hF hlen hpr hpw hlt hW hD
    · refine h2 (y :: ys) hU ?_ hlen hpr hpw hlt hW hD
      simp only [List.foldr_cons, F] at hF ⊢
      exact ⟨by omega, hF.2⟩

theorem ext_peel {fs : List (ℕ × ℕ)} {s U k p E : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (h1 : Ext fs s p (k + 1)) (h2 : Ext fs (p + 2) U (k + 1))
    (h3 : ∀ e, 0 < e → e ≤ E → Ext (fs ++ [(p, e)]) (p + 2) 0 k)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * (p + 2) ^ k) : Ext fs s U (k + 1) := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨hsq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
  have hlen' : ys.length = k := by simpa using hlen
  rcases lt_trichotomy q p with hqlt | heq | hgt
  · exact h1 _ (Or.inr (by simpa using hqlt)) hF hlen hpr hpw hlt hW hD
  · rw [heq] at hF' hpr hpw hlt hW hD
    by_cases haE : a ≤ E
    · have e1 : fs ++ (p, a) :: ys = (fs ++ [(p, a)]) ++ ys := by simp
      rw [e1] at hpr hpw hlt hW hD
      exact h3 a ha haE ys (Or.inl rfl) hF' hlen' hpr hpw hlt hW hD
    · have hall := foldr_all ys _ hF'
      have h5 := tail_size ys hall
      rw [hlen'] at h5
      have h6 : p ^ (E + 1) ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
      have h7 : pp fs * p ^ (E + 1) * (p + 2) ^ k ≤ pp fs * p ^ a * pp ys :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
      rw [pp_append, pp_cons] at hlt
      have h8 : pp fs * (p ^ a * pp ys) = pp fs * p ^ a * pp ys := by ring
      exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)
  · have hge : p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    refine h2 _ hU ?_ hlen hpr hpw hlt hW hD
    simp only [List.foldr_cons, F]
    exact ⟨hge, h2q, hqp, hqodd, ha, hF'⟩

theorem ext_all_e {fs : List (ℕ × ℕ)} {p s U k E : ℕ} (hp : 0 < p)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * s ^ k)
    (h : ∀ e, 0 < e → e ≤ E → Ext (fs ++ [(p, e)]) s U k) :
    ∀ e, 0 < e → Ext (fs ++ [(p, e)]) s U k := by
  intro e he
  by_cases heE : e ≤ E
  · exact h e he heE
  intro ys hU hF hlen hpr hpw hlt hW hD
  have hall := foldr_all ys _ hF
  have h5 := tail_size ys hall
  rw [hlen] at h5
  have h6 : p ^ (E + 1) ≤ p ^ e := Nat.pow_le_pow_right hp (by omega)
  have h7 : pp fs * p ^ (E + 1) * s ^ k ≤ pp fs * p ^ e * pp ys :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
  rw [pp_append, pp_append, pp_cons, pp_nil] at hlt
  have h8 : pp fs * (p ^ e * 1) * pp ys = pp fs * p ^ e * pp ys := by ring
  exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)

theorem ext_peel' {fs : List (ℕ × ℕ)} {s U k p : ℕ} (hodd : p % 2 = 1)
    (h1 : Ext fs s p (k + 1)) (h2 : Ext fs (p + 2) U (k + 1))
    (h3 : ∀ e, 0 < e → Ext (fs ++ [(p, e)]) (p + 2) 0 k) : Ext fs s U (k + 1) := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨hsq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
  have hlen' : ys.length = k := by simpa using hlen
  rcases lt_trichotomy q p with hqlt | heq | hgt
  · exact h1 _ (Or.inr (by simpa using hqlt)) hF hlen hpr hpw hlt hW hD
  · rw [heq] at hF' hpr hpw hlt hW hD
    have e1 : fs ++ (p, a) :: ys = (fs ++ [(p, a)]) ++ ys := by simp
    rw [e1] at hpr hpw hlt hW hD
    exact h3 a ha ys (Or.inl rfl) hF' hlen' hpr hpw hlt hW hD
  · have hge : p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    refine h2 _ hU ?_ hlen hpr hpw hlt hW hD
    simp only [List.foldr_cons, F]
    exact ⟨hge, h2q, hqp, hqodd, ha, hF'⟩


/- Part 4 (worker s175): premise covers inside the search.
A cover pattern (slots, next, rem) is a premise of the link. When the search reaches a prefix that
matches the slots with rem primes left, the premise closes every case from next on, so the search
only runs below next. -/

def Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

theorem ext_empty {fs : List (ℕ × ℕ)} {p k : ℕ} (hp : 0 < p) : Ext fs p p (k + 1) := by
  intro ys hU hF hlen _ _ _ _ _
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  simp only [List.foldr_cons, F] at hF
  obtain ⟨hpq, _⟩ := hF
  rcases hU with h | h
  · omega
  · have h2 := h (q, a) (by simp)
    simp only at h2
    omega

private def matchS : List (ℕ × ℕ × Bool) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | s :: ss, x :: xs => (Nat.beq s.1 x.1 && Nat.ble s.2.1 x.2 && (!s.2.2 || Nat.beq s.2.1 x.2)) && matchS ss xs
  | _, _ => false

private lemma matchS_spec : ∀ (ss : List (ℕ × ℕ × Bool)) (xs : List (ℕ × ℕ)), matchS ss xs = true →
    (∀ x ∈ xs, x.1.Prime) →
    List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) ss xs
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, h, _ => by simp [matchS] at h
  | _ :: _, [], h, _ => by simp [matchS] at h
  | s :: ss, x :: xs, h, hp => by
    simp only [matchS, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine List.Forall₂.cons ⟨hp x (by simp), h1, h2, fun hx => ?_⟩
      (matchS_spec ss xs h4 (fun y hy => hp y (by simp [hy])))
    rcases h3 with h3 | h3
    · rw [hx] at h3; cases h3
    · exact h3

private def covN (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) (fs : List (ℕ × ℕ)) (k : ℕ) : Option ℕ :=
  (pats.find? (fun P => Nat.beq P.2.2 k && matchS P.1 fs)).map (fun P => P.2.1)

private def PatsOK (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) : Prop :=
  ∀ P ∈ pats, Closes P.1 P.2.1 P.2.2 (10 ^ 21)

private lemma covN_ext {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} {fs : List (ℕ × ℕ)} {k nx : ℕ}
    (hP : PatsOK pats) (h : covN pats fs k = some nx) : Ext fs nx 0 k := by
  unfold covN at h
  rcases hf : pats.find? (fun P => Nat.beq P.2.2 k && matchS P.1 fs) with _ | P
  · rw [hf] at h; cases h
  rw [hf] at h
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  have hmem := List.mem_of_find?_eq_some hf
  have hpr := List.find?_some hf
  simp only [Bool.and_eq_true, Nat.beq_eq] at hpr
  obtain ⟨hk, hm⟩ := hpr
  intro ys _ hF hlen hpr' hpw hlt hW hD
  exact hP P hmem fs ys ⟨matchS_spec P.1 fs hm (fun x hx => hpr' x (List.mem_append_left _ hx)), hF,
    hlen.trans hk.symm⟩ ⟨hpr', hpw⟩ hlt hW hD

private lemma foldr_mono : ∀ (ys : List (ℕ × ℕ)) {s t : ℕ}, s ≤ t →
    ys.foldr F (fun _ => True) t → ys.foldr F (fun _ => True) s
  | [], _, _, _, h => h
  | y :: ys, s, t, hst, h => by
    simp only [List.foldr_cons, F] at h ⊢
    exact ⟨le_trans hst h.1, h.2⟩

private lemma ext_up {fs : List (ℕ × ℕ)} {s t U k : ℕ} (h : Ext fs s 0 k) (hst : s ≤ t) : Ext fs t U k := by
  intro ys _ hF hlen hpr hpw hlt hW hD
  exact h ys (Or.inl rfl) (foldr_mono ys hst hF) hlen hpr hpw hlt hW hD

private def wrap (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) (k : ℕ) (g : Fn) : Fn :=
  fun fs N S start U ivs ws =>
    match covN pats fs k with
    | none => g fs N S start U ivs ws
    | some nx => if nx ≤ start then some ws else
        if U ≠ 0 ∧ U ≤ nx then g fs N S start U ivs ws else g fs N S start nx ivs ws

private lemma wrap_sound {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} {k : ℕ} {g : Fn}
    (hP : PatsOK pats) (hg : Sound g k) : Sound (wrap pats k g) k := by
  intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
  unfold wrap at h
  rcases hc : covN pats fs k with _ | nx
  · rw [hc] at h; exact hg _ _ _ _ _ _ _ _ h hN hS hpos hodd h3 hv
  · rw [hc] at h
    simp only at h
    have hcov := covN_ext hP hc
    by_cases h1 : nx ≤ start
    · exact ext_up hcov h1
    · rw [if_neg h1] at h
      by_cases h2 : U ≠ 0 ∧ U ≤ nx
      · rw [if_pos h2] at h; exact hg _ _ _ _ _ _ _ _ h hN hS hpos hodd h3 hv
      · rw [if_neg h2] at h
        exact ext_split (hg _ _ _ _ _ _ _ _ h hN hS hpos hodd h3 hv) (ext_up hcov le_rfl)

private def goW (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) : ℕ → Fn
  | 0 => wrap pats 0 leafG
  | 1 => wrap pats 1 (fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else lpLoop fs N S U ivs 100000 start ws)
  | k + 2 => wrap pats (k + 2) (fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else loopP (goW pats (k + 1)) fs N S (k + 1) U ivs 100000 start ws)

private lemma goW_sound {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} (hP : PatsOK pats) :
    ∀ k, Sound (goW pats k) k
  | 0 => wrap_sound hP leaf_sound
  | 1 => wrap_sound hP (by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    dsimp only at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact lpLoop_sound hN hS hpos (by omega) hv 100000 start ws ws' hodd h3 h)
  | k + 2 => wrap_sound hP (by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    dsimp only at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact loopP_sound (goW_sound hP (k + 1)) hN hS hpos hv 100000 start ws ws' hodd h3 h)

private lemma runW_sound {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} (hP : PatsOK pats) {k : ℕ}
    {fs : List (ℕ × ℕ)} {N S start U : ℕ} {dl : List ℕ}
    {ws : List (List ℕ)} {ivs : List (ℕ × ℕ)} (h : (goW pats k fs N S start U ivs ws).isSome = true)
    (hI : subsetSumIvs dl = ivs) (hdl : nodupBool dl = true) (hdv : dl.all (fun d => decide (N % d = 0)) = true)
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hodd : start % 2 = 1)
    (h3 : 3 ≤ start) (hN0 : 0 < N) : Ext fs start U k := by
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  have hv : ValidIvs N.divisors ivs := by
    rw [← hI]
    refine validIvs_sub ?_ (validIvs_subsetSumIvs dl (nodup_of_nodupBool hdl))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hN0.ne'⟩
  exact goW_sound hP k fs N S start U _ ws ws' h' hN hS hpos hodd h3 hv

private def divL : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: t => (List.range (e + 1)).flatMap (fun a => (divL t).map (fun d => p ^ a * d))

private lemma pp_le_of {l1 l2 : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun x y : ℕ × ℕ => x.1 = y.1 ∧ x.2 ≤ y.2 ∧ 0 < x.1) l1 l2) : pp l1 ≤ pp l2 := by
  induction h with
  | nil => exact le_rfl
  | @cons x y t1 t2 hxy _ ih =>
    obtain ⟨h1, h2, h3⟩ := hxy
    rcases x with ⟨p, e⟩
    rcases y with ⟨q, f⟩
    simp only at h1 h2 h3
    subst h1
    rw [pp_cons, pp_cons]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right h3 h2) ih

private lemma ext_kill {l1 l2 : List (ℕ × ℕ)} {s U k : ℕ}
    (hle : List.Forall₂ (fun x y : ℕ × ℕ => x.1 = y.1 ∧ x.2 ≤ y.2 ∧ 0 < x.1) l1 l2)
    (hk : 10 ^ 21 ≤ pp l1 * s ^ k) : Ext l2 s U k := by
  intro ys _ hF hlen _ _ hlt _ _
  have h5 := tail_size ys (foldr_all ys _ hF)
  rw [hlen] at h5
  rw [pp_append] at hlt
  have := Nat.mul_le_mul (pp_le_of hle) h5
  omega

/- Cheaper root check: divisors built already sorted (descending) by merging, nodup read off strict order. -/
private def mergeF : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, x :: xs, y :: ys => bif Nat.ble y x then x :: mergeF f xs (y :: ys) else y :: mergeF f (x :: xs) ys

private def powsMerge (p : ℕ) (acc : List ℕ) : ℕ → List ℕ
  | 0 => acc
  | e + 1 => mergeF (acc.length * (e + 2)) (acc.map (fun d => d * p ^ (e + 1))) (powsMerge p acc e)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ :=
  fs.foldr (fun pe acc => powsMerge pe.1 acc pe.2) [1]

private def sdec : List ℕ → Bool
  | x :: y :: t => Nat.blt y x && sdec (y :: t)
  | _ => true

private lemma sdec_pw : ∀ l : List ℕ, sdec l = true → l.Pairwise (fun a b => b < a)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: t, h => by
    simp only [sdec, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := sdec_pw (y :: t) h.2
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans ((List.pairwise_cons.mp ih).1 z hz) h.1

private lemma sdec_nodup {l : List ℕ} (h : sdec l = true) : l.Nodup :=
  (sdec_pw l h).imp (fun hab => ne_of_gt hab)

private def RootS (fs gs : List (ℕ × ℕ)) (ivs : List (ℕ × ℕ)) : Bool :=
  decide (subsetSumIvs (divsS gs) = ivs) && sdec (divsS gs) &&
    (divsS gs).all (fun d => decide (pp fs % d = 0)) && fs.all (fun x => decide (0 < x.2)) && decide (0 < pp fs)

private lemma runS {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} (hP : PatsOK pats) {k : ℕ}
    {fs gs : List (ℕ × ℕ)} {ivs : List (ℕ × ℕ)} {s u : ℕ} {ws : List (List ℕ)}
    (hR : RootS fs gs ivs = true) (h : (goW pats k fs (pp fs) (ps fs) s u ivs ws).isSome = true)
    (hodd : s % 2 = 1) (h3 : 3 ≤ s) : Ext fs s u k := by
  simp only [RootS, Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨⟨⟨⟨hI, hdl⟩, hdv⟩, hpos⟩, hN0⟩ := hR
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  have hv : ValidIvs (pp fs).divisors ivs := by
    rw [← hI]
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (sdec_nodup hdl))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hN0.ne'⟩
  exact goW_sound hP k fs (pp fs) (ps fs) s u _ ws ws' h' rfl rfl
    (fun x hx => by simpa using List.all_eq_true.mp hpos x hx) hodd h3 hv


private def mch (I : List (ℕ × ℕ)) (q : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => I
  | e + 1 => minkIvs I q (mch I q e)

private lemma validIvs_mch {N q : ℕ} {I : List (ℕ × ℕ)} (hq : q.Prime) (hnd : ¬ q ∣ N) (hN0 : N ≠ 0)
    (hv : ValidIvs N.divisors I) : ∀ e, ValidIvs (N * q ^ e).divisors (mch I q e)
  | 0 => by simpa [mch] using hv
  | e + 1 => validIvs_step hq hnd hN0 hv (validIvs_mch hq hnd hN0 hv e)

/- A valid interval list for the divisors of pp fs, with positive exponents. -/
private def VR (fs ivs : List (ℕ × ℕ)) : Prop :=
  ValidIvs (pp fs).divisors ivs ∧ (∀ x ∈ fs, 0 < x.2) ∧ 0 < pp fs

private lemma vr_root {fs gs ivs : List (ℕ × ℕ)} (hR : RootS fs gs ivs = true) : VR fs ivs := by
  simp only [RootS, Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨⟨⟨⟨hI, hdl⟩, hdv⟩, hpos⟩, hN0⟩ := hR
  refine ⟨?_, fun x hx => by simpa using List.all_eq_true.mp hpos x hx, hN0⟩
  rw [← hI]
  refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (sdec_nodup hdl))
  intro d hd
  rw [List.mem_toFinset] at hd
  have h4 := List.all_eq_true.mp hdv d hd
  simp only [decide_eq_true_eq] at h4
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hN0.ne'⟩

/- Derived root: append one new prime power, intervals grown by the same Minkowski step as the search. -/
private lemma vr_d {F Fc I : List (ℕ × ℕ)} {q e : ℕ} (h : VR F I) (hq : q.Prime) (hnd : pp F % q ≠ 0)
    (he : 0 < e) (hF : Fc = F ++ [(q, e)]) : VR Fc (mch I q e) := by
  subst hF
  obtain ⟨hv, hpos, hN0⟩ := h
  have hq1 : pp [(q, e)] = q ^ e := by simp [pp]
  refine ⟨?_, ?_, ?_⟩
  · rw [pp_append, hq1]
    exact validIvs_mch hq (fun hd => hnd (Nat.mod_eq_zero_of_dvd hd)) hN0.ne' hv e
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hpos x hx
    · simp only [List.mem_singleton] at hx
      subst hx
      exact he
  · rw [pp_append, hq1]
    exact Nat.mul_pos hN0 (pow_pos hq.pos e)

private lemma runV {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} (hP : PatsOK pats) {k : ℕ}
    {fs ivs : List (ℕ × ℕ)} {s u : ℕ} {ws : List (List ℕ)}
    (hR : VR fs ivs) (h : (goW pats k fs (pp fs) (ps fs) s u ivs ws).isSome = true)
    (hodd : s % 2 = 1) (h3 : 3 ≤ s) : Ext fs s u k := by
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  exact goW_sound hP k fs (pp fs) (ps fs) s u _ ws ws' h' rfl rfl hR.2.1 hodd h3 hR.1

private lemma fk {p a b : ℕ} (h : a ≤ b) (hp : 0 < p := by decide) :
    (p, a).1 = (p, b).1 ∧ (p, a).2 ≤ (p, b).2 ∧ 0 < (p, a).1 := ⟨rfl, h, hp⟩

private def PATS : List (List (ℕ × ℕ × Bool) × ℕ × ℕ) :=
  [([(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false), (37, 1, false)], 39, 2),
   ([(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false)], 39, 3)]

private def Facts : Prop :=
  Closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false), (37, 1, false)] 39 2 (10 ^ 21) ∧
  Closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false)] 39 3 (10 ^ 21)

private lemma hPats (hf : Facts) : PatsOK PATS := by
  intro P hP
  simp only [PATS, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl
  · exact hf.1
  · exact hf.2

def IV (fs : List (ℕ × ℕ)) : List (ℕ × ℕ) := subsetSumIvs (divsS fs)
def GW (k : ℕ) (fs : List (ℕ × ℕ)) (s u : ℕ) (ivs : List (ℕ × ℕ)) (ws : List (List ℕ)) : Bool :=
  (goW PATS k fs (pp fs) (ps fs) s u ivs ws).isSome

private lemma pq17 : Nat.Prime 17 := by norm_num
private lemma pq23 : Nat.Prime 23 := by norm_num
private lemma pq29 : Nat.Prime 29 := by norm_num
private lemma pq31 : Nat.Prime 31 := by norm_num
private def F_r0 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 1), (17, 1), (23, 1), (29, 1)]
private def I_r0 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r0)
private def V_r0 : PLift (RootS F_r0 F_r0 I_r0 = true) := ⟨by decide +kernel⟩
noncomputable def F_r1 : List (ℕ × ℕ) := F_r0 ++ [(31, 1)]
noncomputable def I_r1 : List (ℕ × ℕ) := mch I_r0 31 1
private theorem R_r1 : VR F_r1 I_r1 := vr_d (vr_root V_r0.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w0 : PLift (GW 2 F_r1 33 0 I_r1 [] = true) := ⟨by decide +kernel⟩
private lemma n0 (hP : PatsOK PATS) : Ext F_r1 33 0 2 :=
  (runV hP R_r1 c_w0.down (by decide) (by decide))

noncomputable def F_r2 : List (ℕ × ℕ) := F_r0 ++ [(31, 2)]
noncomputable def I_r2 : List (ℕ × ℕ) := mch I_r0 31 2
private theorem R_r2 : VR F_r2 I_r2 := vr_d (vr_root V_r0.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w1 : PLift (GW 2 F_r2 33 0 I_r2 [] = true) := ⟨by decide +kernel⟩
private lemma n1 (hP : PatsOK PATS) : Ext F_r2 33 0 2 :=
  (runV hP R_r2 c_w1.down (by decide) (by decide))

noncomputable def F_r3 : List (ℕ × ℕ) := F_r0 ++ [(31, 3)]
noncomputable def I_r3 : List (ℕ × ℕ) := mch I_r0 31 3
private theorem R_r3 : VR F_r3 I_r3 := vr_d (vr_root V_r0.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w2 : PLift (GW 2 F_r3 33 0 I_r3 [] = true) := ⟨by decide +kernel⟩
private lemma n2 (hP : PatsOK PATS) : Ext F_r3 33 0 2 :=
  (runV hP R_r3 c_w2.down (by decide) (by decide))

noncomputable def F_r4 : List (ℕ × ℕ) := F_r0 ++ [(31, 4)]
noncomputable def I_r4 : List (ℕ × ℕ) := mch I_r0 31 4
private theorem R_r4 : VR F_r4 I_r4 := vr_d (vr_root V_r0.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w3 : PLift (GW 2 F_r4 33 0 I_r4 [] = true) := ⟨by decide +kernel⟩
private lemma n3 (hP : PatsOK PATS) : Ext F_r4 33 0 2 :=
  (runV hP R_r4 c_w3.down (by decide) (by decide))

noncomputable def F_r5 : List (ℕ × ℕ) := F_r0 ++ [(31, 5)]
noncomputable def I_r5 : List (ℕ × ℕ) := mch I_r0 31 5
private theorem R_r5 : VR F_r5 I_r5 := vr_d (vr_root V_r0.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w4 : PLift (GW 2 F_r5 33 0 I_r5 [] = true) := ⟨by decide +kernel⟩
private lemma n4 (hP : PatsOK PATS) : Ext F_r5 33 0 2 :=
  (runV hP R_r5 c_w4.down (by decide) (by decide))

noncomputable def F_r6 : List (ℕ × ℕ) := F_r0 ++ [(31, 6)]
noncomputable def I_r6 : List (ℕ × ℕ) := mch I_r0 31 6
private theorem R_r6 : VR F_r6 I_r6 := vr_d (vr_root V_r0.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w5 : PLift (GW 2 F_r6 33 0 I_r6 [] = true) := ⟨by decide +kernel⟩
private lemma n5 (hP : PatsOK PATS) : Ext F_r6 33 0 2 :=
  (runV hP R_r6 c_w5.down (by decide) (by decide))

noncomputable def F_r7 : List (ℕ × ℕ) := F_r0 ++ [(31, 7)]
noncomputable def I_r7 : List (ℕ × ℕ) := mch I_r0 31 7
private theorem R_r7 : VR F_r7 I_r7 := vr_d (vr_root V_r0.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w6 : PLift (GW 2 F_r7 33 0 I_r7 [] = true) := ⟨by decide +kernel⟩
private lemma n6 (hP : PatsOK PATS) : Ext F_r7 33 0 2 :=
  (runV hP R_r7 c_w6.down (by decide) (by decide))

private def c_w7 : PLift (GW 3 F_r0 33 0 I_r0 [] = true) := ⟨by decide +kernel⟩
private lemma n7 (hP : PatsOK PATS) : Ext F_r0 31 0 3 :=
  (ext_split (ext_peel (fs := F_r0) (p := 31) (E := 7) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r0) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n0 hP, n1 hP, n2 hP, n3 hP, n4 hP, n5 hP, n6 hP]) (by decide)) (runS hP V_r0.down c_w7.down (by decide) (by decide)))

private def F_r8 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 1), (17, 2), (23, 1), (29, 1)]
private def I_r8 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r8)
private def V_r8 : PLift (RootS F_r8 F_r8 I_r8 = true) := ⟨by decide +kernel⟩
noncomputable def F_r9 : List (ℕ × ℕ) := F_r8 ++ [(31, 1)]
noncomputable def I_r9 : List (ℕ × ℕ) := mch I_r8 31 1
private theorem R_r9 : VR F_r9 I_r9 := vr_d (vr_root V_r8.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w8 : PLift (GW 2 F_r9 33 0 I_r9 [] = true) := ⟨by decide +kernel⟩
private lemma n8 (hP : PatsOK PATS) : Ext F_r9 33 0 2 :=
  (runV hP R_r9 c_w8.down (by decide) (by decide))

noncomputable def F_r10 : List (ℕ × ℕ) := F_r8 ++ [(31, 2)]
noncomputable def I_r10 : List (ℕ × ℕ) := mch I_r8 31 2
private theorem R_r10 : VR F_r10 I_r10 := vr_d (vr_root V_r8.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w9 : PLift (GW 2 F_r10 33 0 I_r10 [] = true) := ⟨by decide +kernel⟩
private lemma n9 (hP : PatsOK PATS) : Ext F_r10 33 0 2 :=
  (runV hP R_r10 c_w9.down (by decide) (by decide))

noncomputable def F_r11 : List (ℕ × ℕ) := F_r8 ++ [(31, 3)]
noncomputable def I_r11 : List (ℕ × ℕ) := mch I_r8 31 3
private theorem R_r11 : VR F_r11 I_r11 := vr_d (vr_root V_r8.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w10 : PLift (GW 2 F_r11 33 0 I_r11 [] = true) := ⟨by decide +kernel⟩
private lemma n10 (hP : PatsOK PATS) : Ext F_r11 33 0 2 :=
  (runV hP R_r11 c_w10.down (by decide) (by decide))

noncomputable def F_r12 : List (ℕ × ℕ) := F_r8 ++ [(31, 4)]
noncomputable def I_r12 : List (ℕ × ℕ) := mch I_r8 31 4
private theorem R_r12 : VR F_r12 I_r12 := vr_d (vr_root V_r8.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w11 : PLift (GW 2 F_r12 33 0 I_r12 [] = true) := ⟨by decide +kernel⟩
private lemma n11 (hP : PatsOK PATS) : Ext F_r12 33 0 2 :=
  (runV hP R_r12 c_w11.down (by decide) (by decide))

noncomputable def F_r13 : List (ℕ × ℕ) := F_r8 ++ [(31, 5)]
noncomputable def I_r13 : List (ℕ × ℕ) := mch I_r8 31 5
private theorem R_r13 : VR F_r13 I_r13 := vr_d (vr_root V_r8.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w12 : PLift (GW 2 F_r13 33 0 I_r13 [] = true) := ⟨by decide +kernel⟩
private lemma n12 (hP : PatsOK PATS) : Ext F_r13 33 0 2 :=
  (runV hP R_r13 c_w12.down (by decide) (by decide))

noncomputable def F_r14 : List (ℕ × ℕ) := F_r8 ++ [(31, 6)]
noncomputable def I_r14 : List (ℕ × ℕ) := mch I_r8 31 6
private theorem R_r14 : VR F_r14 I_r14 := vr_d (vr_root V_r8.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w13 : PLift (GW 2 F_r14 33 0 I_r14 [] = true) := ⟨by decide +kernel⟩
private lemma n13 (hP : PatsOK PATS) : Ext F_r14 33 0 2 :=
  (runV hP R_r14 c_w13.down (by decide) (by decide))

private def c_w14 : PLift (GW 3 F_r8 33 0 I_r8 [] = true) := ⟨by decide +kernel⟩
private lemma n14 (hP : PatsOK PATS) : Ext F_r8 31 0 3 :=
  (ext_split (ext_peel (fs := F_r8) (p := 31) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r8) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n8 hP, n9 hP, n10 hP, n11 hP, n12 hP, n13 hP]) (by decide)) (runS hP V_r8.down c_w14.down (by decide) (by decide)))

private def F_r15 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 1), (17, 3), (23, 1), (29, 1)]
private def I_r15 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r15)
private def V_r15 : PLift (RootS F_r15 F_r15 I_r15 = true) := ⟨by decide +kernel⟩
private def c_w15 : PLift (GW 3 F_r15 31 0 I_r15 [] = true) := ⟨by decide +kernel⟩
private lemma n15 (hP : PatsOK PATS) : Ext F_r15 31 0 3 :=
  (runS hP V_r15.down c_w15.down (by decide) (by decide))

private def F_r16 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 1), (17, 4), (23, 1), (29, 1)]
private def I_r16 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r16)
private def V_r16 : PLift (RootS F_r16 F_r16 I_r16 = true) := ⟨by decide +kernel⟩
private def c_w16 : PLift (GW 3 F_r16 31 0 I_r16 [] = true) := ⟨by decide +kernel⟩
private lemma n16 (hP : PatsOK PATS) : Ext F_r16 31 0 3 :=
  (runS hP V_r16.down c_w16.down (by decide) (by decide))

private def F_r17 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 1), (17, 5), (23, 1), (29, 1)]
private def I_r17 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r17)
private def V_r17 : PLift (RootS F_r17 F_r17 I_r17 = true) := ⟨by decide +kernel⟩
private def c_w17 : PLift (GW 3 F_r17 31 0 I_r17 [] = true) := ⟨by decide +kernel⟩
private lemma n17 (hP : PatsOK PATS) : Ext F_r17 31 0 3 :=
  (runS hP V_r17.down c_w17.down (by decide) (by decide))

private def F_r18 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 1), (17, 6), (23, 1)]
private def I_r18 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r18)
private def V_r18 : PLift (RootS F_r18 F_r18 I_r18 = true) := ⟨by decide +kernel⟩
noncomputable def F_r19 : List (ℕ × ℕ) := F_r18 ++ [(29, 1)]
noncomputable def I_r19 : List (ℕ × ℕ) := mch I_r18 29 1
private theorem R_r19 : VR F_r19 I_r19 := vr_d (vr_root V_r18.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w18 : PLift (GW 3 F_r19 31 0 I_r19 [] = true) := ⟨by decide +kernel⟩
private lemma n18 (hP : PatsOK PATS) : Ext F_r19 31 0 3 :=
  (runV hP R_r19 c_w18.down (by decide) (by decide))

private def F_r20 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 1), (17, 7), (23, 1)]
private def I_r20 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r20)
private def V_r20 : PLift (RootS F_r20 F_r20 I_r20 = true) := ⟨by decide +kernel⟩
noncomputable def F_r21 : List (ℕ × ℕ) := F_r20 ++ [(29, 1)]
noncomputable def I_r21 : List (ℕ × ℕ) := mch I_r20 29 1
private theorem R_r21 : VR F_r21 I_r21 := vr_d (vr_root V_r20.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w19 : PLift (GW 3 F_r21 31 0 I_r21 [] = true) := ⟨by decide +kernel⟩
private lemma n19 (hP : PatsOK PATS) : Ext F_r21 31 0 3 :=
  (runV hP R_r21 c_w19.down (by decide) (by decide))

private def F_r22 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 1), (17, 8), (23, 1)]
private def I_r22 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r22)
private def V_r22 : PLift (RootS F_r22 F_r22 I_r22 = true) := ⟨by decide +kernel⟩
noncomputable def F_r23 : List (ℕ × ℕ) := F_r22 ++ [(29, 1)]
noncomputable def I_r23 : List (ℕ × ℕ) := mch I_r22 29 1
private theorem R_r23 : VR F_r23 I_r23 := vr_d (vr_root V_r22.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w20 : PLift (GW 3 F_r23 31 0 I_r23 [] = true) := ⟨by decide +kernel⟩
private lemma n20 (hP : PatsOK PATS) : Ext F_r23 31 0 3 :=
  (runV hP R_r23 c_w20.down (by decide) (by decide))

private def F_r24 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 1), (17, 9), (23, 1)]
private def I_r24 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r24)
private def V_r24 : PLift (RootS F_r24 F_r24 I_r24 = true) := ⟨by decide +kernel⟩
noncomputable def F_r25 : List (ℕ × ℕ) := F_r24 ++ [(29, 1)]
noncomputable def I_r25 : List (ℕ × ℕ) := mch I_r24 29 1
private theorem R_r25 : VR F_r25 I_r25 := vr_d (vr_root V_r24.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w21 : PLift (GW 3 F_r25 31 0 I_r25 [] = true) := ⟨by decide +kernel⟩
private lemma n21 (hP : PatsOK PATS) : Ext F_r25 31 0 3 :=
  (runV hP R_r25 c_w21.down (by decide) (by decide))

private def F_r26 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 2), (17, 1), (23, 1), (29, 1)]
private def I_r26 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r26)
private def V_r26 : PLift (RootS F_r26 F_r26 I_r26 = true) := ⟨by decide +kernel⟩
noncomputable def F_r27 : List (ℕ × ℕ) := F_r26 ++ [(31, 1)]
noncomputable def I_r27 : List (ℕ × ℕ) := mch I_r26 31 1
private theorem R_r27 : VR F_r27 I_r27 := vr_d (vr_root V_r26.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w22 : PLift (GW 2 F_r27 33 0 I_r27 [] = true) := ⟨by decide +kernel⟩
private lemma n22 (hP : PatsOK PATS) : Ext F_r27 33 0 2 :=
  (runV hP R_r27 c_w22.down (by decide) (by decide))

noncomputable def F_r28 : List (ℕ × ℕ) := F_r26 ++ [(31, 2)]
noncomputable def I_r28 : List (ℕ × ℕ) := mch I_r26 31 2
private theorem R_r28 : VR F_r28 I_r28 := vr_d (vr_root V_r26.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w23 : PLift (GW 2 F_r28 33 0 I_r28 [[1341, 850, 844, 770, 864, 144, 5, 0]] = true) := ⟨by decide +kernel⟩
private lemma n23 (hP : PatsOK PATS) : Ext F_r28 33 0 2 :=
  (runV hP R_r28 c_w23.down (by decide) (by decide))

noncomputable def F_r29 : List (ℕ × ℕ) := F_r26 ++ [(31, 3)]
noncomputable def I_r29 : List (ℕ × ℕ) := mch I_r26 31 3
private theorem R_r29 : VR F_r29 I_r29 := vr_d (vr_root V_r26.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w24 : PLift (GW 2 F_r29 33 0 I_r29 [] = true) := ⟨by decide +kernel⟩
private lemma n24 (hP : PatsOK PATS) : Ext F_r29 33 0 2 :=
  (runV hP R_r29 c_w24.down (by decide) (by decide))

noncomputable def F_r30 : List (ℕ × ℕ) := F_r26 ++ [(31, 4)]
noncomputable def I_r30 : List (ℕ × ℕ) := mch I_r26 31 4
private theorem R_r30 : VR F_r30 I_r30 := vr_d (vr_root V_r26.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w25 : PLift (GW 2 F_r30 33 0 I_r30 [] = true) := ⟨by decide +kernel⟩
private lemma n25 (hP : PatsOK PATS) : Ext F_r30 33 0 2 :=
  (runV hP R_r30 c_w25.down (by decide) (by decide))

noncomputable def F_r31 : List (ℕ × ℕ) := F_r26 ++ [(31, 5)]
noncomputable def I_r31 : List (ℕ × ℕ) := mch I_r26 31 5
private theorem R_r31 : VR F_r31 I_r31 := vr_d (vr_root V_r26.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w26 : PLift (GW 2 F_r31 33 0 I_r31 [] = true) := ⟨by decide +kernel⟩
private lemma n26 (hP : PatsOK PATS) : Ext F_r31 33 0 2 :=
  (runV hP R_r31 c_w26.down (by decide) (by decide))

noncomputable def F_r32 : List (ℕ × ℕ) := F_r26 ++ [(31, 6)]
noncomputable def I_r32 : List (ℕ × ℕ) := mch I_r26 31 6
private theorem R_r32 : VR F_r32 I_r32 := vr_d (vr_root V_r26.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w27 : PLift (GW 2 F_r32 33 0 I_r32 [] = true) := ⟨by decide +kernel⟩
private lemma n27 (hP : PatsOK PATS) : Ext F_r32 33 0 2 :=
  (runV hP R_r32 c_w27.down (by decide) (by decide))

noncomputable def F_r33 : List (ℕ × ℕ) := F_r26 ++ [(31, 7)]
noncomputable def I_r33 : List (ℕ × ℕ) := mch I_r26 31 7
private theorem R_r33 : VR F_r33 I_r33 := vr_d (vr_root V_r26.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w28 : PLift (GW 2 F_r33 33 0 I_r33 [] = true) := ⟨by decide +kernel⟩
private lemma n28 (hP : PatsOK PATS) : Ext F_r33 33 0 2 :=
  (runV hP R_r33 c_w28.down (by decide) (by decide))

private def c_w29 : PLift (GW 3 F_r26 33 0 I_r26 [] = true) := ⟨by decide +kernel⟩
private lemma n29 (hP : PatsOK PATS) : Ext F_r26 31 0 3 :=
  (ext_split (ext_peel (fs := F_r26) (p := 31) (E := 7) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r26) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n22 hP, n23 hP, n24 hP, n25 hP, n26 hP, n27 hP, n28 hP]) (by decide)) (runS hP V_r26.down c_w29.down (by decide) (by decide)))

private def F_r34 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 2), (17, 2), (23, 1), (29, 1)]
private def I_r34 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r34)
private def V_r34 : PLift (RootS F_r34 F_r34 I_r34 = true) := ⟨by decide +kernel⟩
noncomputable def F_r35 : List (ℕ × ℕ) := F_r34 ++ [(31, 1)]
noncomputable def I_r35 : List (ℕ × ℕ) := mch I_r34 31 1
private theorem R_r35 : VR F_r35 I_r35 := vr_d (vr_root V_r34.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w30 : PLift (GW 2 F_r35 33 0 I_r35 [] = true) := ⟨by decide +kernel⟩
private lemma n30 (hP : PatsOK PATS) : Ext F_r35 33 0 2 :=
  (runV hP R_r35 c_w30.down (by decide) (by decide))

noncomputable def F_r36 : List (ℕ × ℕ) := F_r34 ++ [(31, 2)]
noncomputable def I_r36 : List (ℕ × ℕ) := mch I_r34 31 2
private theorem R_r36 : VR F_r36 I_r36 := vr_d (vr_root V_r34.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w31 : PLift (GW 2 F_r36 33 0 I_r36 [] = true) := ⟨by decide +kernel⟩
private lemma n31 (hP : PatsOK PATS) : Ext F_r36 33 0 2 :=
  (runV hP R_r36 c_w31.down (by decide) (by decide))

noncomputable def F_r37 : List (ℕ × ℕ) := F_r34 ++ [(31, 3)]
noncomputable def I_r37 : List (ℕ × ℕ) := mch I_r34 31 3
private theorem R_r37 : VR F_r37 I_r37 := vr_d (vr_root V_r34.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w32 : PLift (GW 2 F_r37 33 0 I_r37 [] = true) := ⟨by decide +kernel⟩
private lemma n32 (hP : PatsOK PATS) : Ext F_r37 33 0 2 :=
  (runV hP R_r37 c_w32.down (by decide) (by decide))

noncomputable def F_r38 : List (ℕ × ℕ) := F_r34 ++ [(31, 4)]
noncomputable def I_r38 : List (ℕ × ℕ) := mch I_r34 31 4
private theorem R_r38 : VR F_r38 I_r38 := vr_d (vr_root V_r34.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w33 : PLift (GW 2 F_r38 33 0 I_r38 [] = true) := ⟨by decide +kernel⟩
private lemma n33 (hP : PatsOK PATS) : Ext F_r38 33 0 2 :=
  (runV hP R_r38 c_w33.down (by decide) (by decide))

noncomputable def F_r39 : List (ℕ × ℕ) := F_r34 ++ [(31, 5)]
noncomputable def I_r39 : List (ℕ × ℕ) := mch I_r34 31 5
private theorem R_r39 : VR F_r39 I_r39 := vr_d (vr_root V_r34.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w34 : PLift (GW 2 F_r39 33 0 I_r39 [] = true) := ⟨by decide +kernel⟩
private lemma n34 (hP : PatsOK PATS) : Ext F_r39 33 0 2 :=
  (runV hP R_r39 c_w34.down (by decide) (by decide))

noncomputable def F_r40 : List (ℕ × ℕ) := F_r34 ++ [(31, 6)]
noncomputable def I_r40 : List (ℕ × ℕ) := mch I_r34 31 6
private theorem R_r40 : VR F_r40 I_r40 := vr_d (vr_root V_r34.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w35 : PLift (GW 2 F_r40 33 0 I_r40 [] = true) := ⟨by decide +kernel⟩
private lemma n35 (hP : PatsOK PATS) : Ext F_r40 33 0 2 :=
  (runV hP R_r40 c_w35.down (by decide) (by decide))

private def c_w36 : PLift (GW 3 F_r34 33 0 I_r34 [] = true) := ⟨by decide +kernel⟩
private lemma n36 (hP : PatsOK PATS) : Ext F_r34 31 0 3 :=
  (ext_split (ext_peel (fs := F_r34) (p := 31) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r34) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n30 hP, n31 hP, n32 hP, n33 hP, n34 hP, n35 hP]) (by decide)) (runS hP V_r34.down c_w36.down (by decide) (by decide)))

private def F_r41 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 2), (17, 3), (23, 1), (29, 1)]
private def I_r41 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r41)
private def V_r41 : PLift (RootS F_r41 F_r41 I_r41 = true) := ⟨by decide +kernel⟩
noncomputable def F_r42 : List (ℕ × ℕ) := F_r41 ++ [(31, 1)]
noncomputable def I_r42 : List (ℕ × ℕ) := mch I_r41 31 1
private theorem R_r42 : VR F_r42 I_r42 := vr_d (vr_root V_r41.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w37 : PLift (GW 2 F_r42 33 0 I_r42 [] = true) := ⟨by decide +kernel⟩
private lemma n37 (hP : PatsOK PATS) : Ext F_r42 33 0 2 :=
  (runV hP R_r42 c_w37.down (by decide) (by decide))

noncomputable def F_r43 : List (ℕ × ℕ) := F_r41 ++ [(31, 2)]
noncomputable def I_r43 : List (ℕ × ℕ) := mch I_r41 31 2
private theorem R_r43 : VR F_r43 I_r43 := vr_d (vr_root V_r41.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w38 : PLift (GW 2 F_r43 33 0 I_r43 [] = true) := ⟨by decide +kernel⟩
private lemma n38 (hP : PatsOK PATS) : Ext F_r43 33 0 2 :=
  (runV hP R_r43 c_w38.down (by decide) (by decide))

noncomputable def F_r44 : List (ℕ × ℕ) := F_r41 ++ [(31, 3)]
noncomputable def I_r44 : List (ℕ × ℕ) := mch I_r41 31 3
private theorem R_r44 : VR F_r44 I_r44 := vr_d (vr_root V_r41.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w39 : PLift (GW 2 F_r44 33 0 I_r44 [] = true) := ⟨by decide +kernel⟩
private lemma n39 (hP : PatsOK PATS) : Ext F_r44 33 0 2 :=
  (runV hP R_r44 c_w39.down (by decide) (by decide))

noncomputable def F_r45 : List (ℕ × ℕ) := F_r41 ++ [(31, 4)]
noncomputable def I_r45 : List (ℕ × ℕ) := mch I_r41 31 4
private theorem R_r45 : VR F_r45 I_r45 := vr_d (vr_root V_r41.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w40 : PLift (GW 2 F_r45 33 0 I_r45 [] = true) := ⟨by decide +kernel⟩
private lemma n40 (hP : PatsOK PATS) : Ext F_r45 33 0 2 :=
  (runV hP R_r45 c_w40.down (by decide) (by decide))

noncomputable def F_r46 : List (ℕ × ℕ) := F_r41 ++ [(31, 5)]
noncomputable def I_r46 : List (ℕ × ℕ) := mch I_r41 31 5
private theorem R_r46 : VR F_r46 I_r46 := vr_d (vr_root V_r41.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w41 : PLift (GW 2 F_r46 33 0 I_r46 [] = true) := ⟨by decide +kernel⟩
private lemma n41 (hP : PatsOK PATS) : Ext F_r46 33 0 2 :=
  (runV hP R_r46 c_w41.down (by decide) (by decide))

private def c_w42 : PLift (GW 3 F_r41 33 0 I_r41 [] = true) := ⟨by decide +kernel⟩
private lemma n42 (hP : PatsOK PATS) : Ext F_r41 31 0 3 :=
  (ext_split (ext_peel (fs := F_r41) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r41) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n37 hP, n38 hP, n39 hP, n40 hP, n41 hP]) (by decide)) (runS hP V_r41.down c_w42.down (by decide) (by decide)))

private def F_r47 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 2), (17, 4), (23, 1)]
private def I_r47 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r47)
private def V_r47 : PLift (RootS F_r47 F_r47 I_r47 = true) := ⟨by decide +kernel⟩
noncomputable def F_r48 : List (ℕ × ℕ) := F_r47 ++ [(29, 1)]
noncomputable def I_r48 : List (ℕ × ℕ) := mch I_r47 29 1
private theorem R_r48 : VR F_r48 I_r48 := vr_d (vr_root V_r47.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w43 : PLift (GW 3 F_r48 31 0 I_r48 [] = true) := ⟨by decide +kernel⟩
private lemma n43 (hP : PatsOK PATS) : Ext F_r48 31 0 3 :=
  (runV hP R_r48 c_w43.down (by decide) (by decide))

private def F_r49 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 2), (17, 5), (23, 1)]
private def I_r49 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r49)
private def V_r49 : PLift (RootS F_r49 F_r49 I_r49 = true) := ⟨by decide +kernel⟩
noncomputable def F_r50 : List (ℕ × ℕ) := F_r49 ++ [(29, 1)]
noncomputable def I_r50 : List (ℕ × ℕ) := mch I_r49 29 1
private theorem R_r50 : VR F_r50 I_r50 := vr_d (vr_root V_r49.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w44 : PLift (GW 3 F_r50 31 0 I_r50 [] = true) := ⟨by decide +kernel⟩
private lemma n44 (hP : PatsOK PATS) : Ext F_r50 31 0 3 :=
  (runV hP R_r50 c_w44.down (by decide) (by decide))

private def F_r51 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 2), (17, 6), (23, 1)]
private def I_r51 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r51)
private def V_r51 : PLift (RootS F_r51 F_r51 I_r51 = true) := ⟨by decide +kernel⟩
noncomputable def F_r52 : List (ℕ × ℕ) := F_r51 ++ [(29, 1)]
noncomputable def I_r52 : List (ℕ × ℕ) := mch I_r51 29 1
private theorem R_r52 : VR F_r52 I_r52 := vr_d (vr_root V_r51.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w45 : PLift (GW 3 F_r52 31 0 I_r52 [] = true) := ⟨by decide +kernel⟩
private lemma n45 (hP : PatsOK PATS) : Ext F_r52 31 0 3 :=
  (runV hP R_r52 c_w45.down (by decide) (by decide))

private def F_r53 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 2), (17, 7), (23, 1)]
private def I_r53 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r53)
private def V_r53 : PLift (RootS F_r53 F_r53 I_r53 = true) := ⟨by decide +kernel⟩
noncomputable def F_r54 : List (ℕ × ℕ) := F_r53 ++ [(29, 1)]
noncomputable def I_r54 : List (ℕ × ℕ) := mch I_r53 29 1
private theorem R_r54 : VR F_r54 I_r54 := vr_d (vr_root V_r53.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w46 : PLift (GW 3 F_r54 31 0 I_r54 [] = true) := ⟨by decide +kernel⟩
private lemma n46 (hP : PatsOK PATS) : Ext F_r54 31 0 3 :=
  (runV hP R_r54 c_w46.down (by decide) (by decide))

private def F_r55 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 2), (17, 8)]
private def I_r55 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r55)
private def V_r55 : PLift (RootS F_r55 F_r55 I_r55 = true) := ⟨by decide +kernel⟩
noncomputable def F_r56 : List (ℕ × ℕ) := F_r55 ++ [(23, 1)]
noncomputable def I_r56 : List (ℕ × ℕ) := mch I_r55 23 1
private theorem R_r56 : VR F_r56 I_r56 := vr_d (vr_root V_r55.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r57 : List (ℕ × ℕ) := F_r56 ++ [(29, 1)]
noncomputable def I_r57 : List (ℕ × ℕ) := mch I_r56 29 1
private theorem R_r57 : VR F_r57 I_r57 := vr_d R_r56 pq29 (by decide +kernel) (by decide) rfl
private def c_w47 : PLift (GW 3 F_r57 31 0 I_r57 [] = true) := ⟨by decide +kernel⟩
private lemma n47 (hP : PatsOK PATS) : Ext F_r57 31 0 3 :=
  (runV hP R_r57 c_w47.down (by decide) (by decide))

private def F_r58 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 3), (17, 1), (23, 1), (29, 1)]
private def I_r58 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r58)
private def V_r58 : PLift (RootS F_r58 F_r58 I_r58 = true) := ⟨by decide +kernel⟩
noncomputable def F_r59 : List (ℕ × ℕ) := F_r58 ++ [(31, 1)]
noncomputable def I_r59 : List (ℕ × ℕ) := mch I_r58 31 1
private theorem R_r59 : VR F_r59 I_r59 := vr_d (vr_root V_r58.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w48 : PLift (GW 2 F_r59 33 0 I_r59 [] = true) := ⟨by decide +kernel⟩
private lemma n48 (hP : PatsOK PATS) : Ext F_r59 33 0 2 :=
  (runV hP R_r59 c_w48.down (by decide) (by decide))

noncomputable def F_r60 : List (ℕ × ℕ) := F_r58 ++ [(31, 2)]
noncomputable def I_r60 : List (ℕ × ℕ) := mch I_r58 31 2
private theorem R_r60 : VR F_r60 I_r60 := vr_d (vr_root V_r58.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w49 : PLift (GW 2 F_r60 33 0 I_r60 [] = true) := ⟨by decide +kernel⟩
private lemma n49 (hP : PatsOK PATS) : Ext F_r60 33 0 2 :=
  (runV hP R_r60 c_w49.down (by decide) (by decide))

noncomputable def F_r61 : List (ℕ × ℕ) := F_r58 ++ [(31, 3)]
noncomputable def I_r61 : List (ℕ × ℕ) := mch I_r58 31 3
private theorem R_r61 : VR F_r61 I_r61 := vr_d (vr_root V_r58.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w50 : PLift (GW 2 F_r61 33 0 I_r61 [] = true) := ⟨by decide +kernel⟩
private lemma n50 (hP : PatsOK PATS) : Ext F_r61 33 0 2 :=
  (runV hP R_r61 c_w50.down (by decide) (by decide))

noncomputable def F_r62 : List (ℕ × ℕ) := F_r58 ++ [(31, 4)]
noncomputable def I_r62 : List (ℕ × ℕ) := mch I_r58 31 4
private theorem R_r62 : VR F_r62 I_r62 := vr_d (vr_root V_r58.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w51 : PLift (GW 2 F_r62 33 0 I_r62 [] = true) := ⟨by decide +kernel⟩
private lemma n51 (hP : PatsOK PATS) : Ext F_r62 33 0 2 :=
  (runV hP R_r62 c_w51.down (by decide) (by decide))

noncomputable def F_r63 : List (ℕ × ℕ) := F_r58 ++ [(31, 5)]
noncomputable def I_r63 : List (ℕ × ℕ) := mch I_r58 31 5
private theorem R_r63 : VR F_r63 I_r63 := vr_d (vr_root V_r58.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w52 : PLift (GW 2 F_r63 33 0 I_r63 [] = true) := ⟨by decide +kernel⟩
private lemma n52 (hP : PatsOK PATS) : Ext F_r63 33 0 2 :=
  (runV hP R_r63 c_w52.down (by decide) (by decide))

noncomputable def F_r64 : List (ℕ × ℕ) := F_r58 ++ [(31, 6)]
noncomputable def I_r64 : List (ℕ × ℕ) := mch I_r58 31 6
private theorem R_r64 : VR F_r64 I_r64 := vr_d (vr_root V_r58.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w53 : PLift (GW 2 F_r64 33 0 I_r64 [] = true) := ⟨by decide +kernel⟩
private lemma n53 (hP : PatsOK PATS) : Ext F_r64 33 0 2 :=
  (runV hP R_r64 c_w53.down (by decide) (by decide))

private def c_w54 : PLift (GW 3 F_r58 33 0 I_r58 [] = true) := ⟨by decide +kernel⟩
private lemma n54 (hP : PatsOK PATS) : Ext F_r58 31 0 3 :=
  (ext_split (ext_peel (fs := F_r58) (p := 31) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r58) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n48 hP, n49 hP, n50 hP, n51 hP, n52 hP, n53 hP]) (by decide)) (runS hP V_r58.down c_w54.down (by decide) (by decide)))

private def F_r65 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 3), (17, 2), (23, 1), (29, 1)]
private def I_r65 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r65)
private def V_r65 : PLift (RootS F_r65 F_r65 I_r65 = true) := ⟨by decide +kernel⟩
noncomputable def F_r66 : List (ℕ × ℕ) := F_r65 ++ [(31, 1)]
noncomputable def I_r66 : List (ℕ × ℕ) := mch I_r65 31 1
private theorem R_r66 : VR F_r66 I_r66 := vr_d (vr_root V_r65.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w55 : PLift (GW 2 F_r66 33 0 I_r66 [] = true) := ⟨by decide +kernel⟩
private lemma n55 (hP : PatsOK PATS) : Ext F_r66 33 0 2 :=
  (runV hP R_r66 c_w55.down (by decide) (by decide))

noncomputable def F_r67 : List (ℕ × ℕ) := F_r65 ++ [(31, 2)]
noncomputable def I_r67 : List (ℕ × ℕ) := mch I_r65 31 2
private theorem R_r67 : VR F_r67 I_r67 := vr_d (vr_root V_r65.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w56 : PLift (GW 2 F_r67 33 0 I_r67 [] = true) := ⟨by decide +kernel⟩
private lemma n56 (hP : PatsOK PATS) : Ext F_r67 33 0 2 :=
  (runV hP R_r67 c_w56.down (by decide) (by decide))

noncomputable def F_r68 : List (ℕ × ℕ) := F_r65 ++ [(31, 3)]
noncomputable def I_r68 : List (ℕ × ℕ) := mch I_r65 31 3
private theorem R_r68 : VR F_r68 I_r68 := vr_d (vr_root V_r65.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w57 : PLift (GW 2 F_r68 33 0 I_r68 [] = true) := ⟨by decide +kernel⟩
private lemma n57 (hP : PatsOK PATS) : Ext F_r68 33 0 2 :=
  (runV hP R_r68 c_w57.down (by decide) (by decide))

noncomputable def F_r69 : List (ℕ × ℕ) := F_r65 ++ [(31, 4)]
noncomputable def I_r69 : List (ℕ × ℕ) := mch I_r65 31 4
private theorem R_r69 : VR F_r69 I_r69 := vr_d (vr_root V_r65.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w58 : PLift (GW 2 F_r69 33 0 I_r69 [] = true) := ⟨by decide +kernel⟩
private lemma n58 (hP : PatsOK PATS) : Ext F_r69 33 0 2 :=
  (runV hP R_r69 c_w58.down (by decide) (by decide))

noncomputable def F_r70 : List (ℕ × ℕ) := F_r65 ++ [(31, 5)]
noncomputable def I_r70 : List (ℕ × ℕ) := mch I_r65 31 5
private theorem R_r70 : VR F_r70 I_r70 := vr_d (vr_root V_r65.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w59 : PLift (GW 2 F_r70 33 0 I_r70 [] = true) := ⟨by decide +kernel⟩
private lemma n59 (hP : PatsOK PATS) : Ext F_r70 33 0 2 :=
  (runV hP R_r70 c_w59.down (by decide) (by decide))

private def c_w60 : PLift (GW 3 F_r65 33 0 I_r65 [] = true) := ⟨by decide +kernel⟩
private lemma n60 (hP : PatsOK PATS) : Ext F_r65 31 0 3 :=
  (ext_split (ext_peel (fs := F_r65) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r65) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n55 hP, n56 hP, n57 hP, n58 hP, n59 hP]) (by decide)) (runS hP V_r65.down c_w60.down (by decide) (by decide)))

private def F_r71 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 3), (17, 3), (23, 1)]
private def I_r71 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r71)
private def V_r71 : PLift (RootS F_r71 F_r71 I_r71 = true) := ⟨by decide +kernel⟩
noncomputable def F_r72 : List (ℕ × ℕ) := F_r71 ++ [(29, 1)]
noncomputable def I_r72 : List (ℕ × ℕ) := mch I_r71 29 1
private theorem R_r72 : VR F_r72 I_r72 := vr_d (vr_root V_r71.down) pq29 (by decide +kernel) (by decide) rfl
noncomputable def F_r73 : List (ℕ × ℕ) := F_r72 ++ [(31, 1)]
noncomputable def I_r73 : List (ℕ × ℕ) := mch I_r72 31 1
private theorem R_r73 : VR F_r73 I_r73 := vr_d R_r72 pq31 (by decide +kernel) (by decide) rfl
private def c_w61 : PLift (GW 2 F_r73 33 0 I_r73 [] = true) := ⟨by decide +kernel⟩
private lemma n61 (hP : PatsOK PATS) : Ext F_r73 33 0 2 :=
  (runV hP R_r73 c_w61.down (by decide) (by decide))

noncomputable def F_r74 : List (ℕ × ℕ) := F_r72 ++ [(31, 2)]
noncomputable def I_r74 : List (ℕ × ℕ) := mch I_r72 31 2
private theorem R_r74 : VR F_r74 I_r74 := vr_d R_r72 pq31 (by decide +kernel) (by decide) rfl
private def c_w62 : PLift (GW 2 F_r74 33 0 I_r74 [] = true) := ⟨by decide +kernel⟩
private lemma n62 (hP : PatsOK PATS) : Ext F_r74 33 0 2 :=
  (runV hP R_r74 c_w62.down (by decide) (by decide))

noncomputable def F_r75 : List (ℕ × ℕ) := F_r72 ++ [(31, 3)]
noncomputable def I_r75 : List (ℕ × ℕ) := mch I_r72 31 3
private theorem R_r75 : VR F_r75 I_r75 := vr_d R_r72 pq31 (by decide +kernel) (by decide) rfl
private def c_w63 : PLift (GW 2 F_r75 33 0 I_r75 [] = true) := ⟨by decide +kernel⟩
private lemma n63 (hP : PatsOK PATS) : Ext F_r75 33 0 2 :=
  (runV hP R_r75 c_w63.down (by decide) (by decide))

noncomputable def F_r76 : List (ℕ × ℕ) := F_r72 ++ [(31, 4)]
noncomputable def I_r76 : List (ℕ × ℕ) := mch I_r72 31 4
private theorem R_r76 : VR F_r76 I_r76 := vr_d R_r72 pq31 (by decide +kernel) (by decide) rfl
private def c_w64 : PLift (GW 2 F_r76 33 0 I_r76 [] = true) := ⟨by decide +kernel⟩
private lemma n64 (hP : PatsOK PATS) : Ext F_r76 33 0 2 :=
  (runV hP R_r76 c_w64.down (by decide) (by decide))

private def c_w65 : PLift (GW 3 F_r72 33 0 I_r72 [] = true) := ⟨by decide +kernel⟩
private lemma n65 (hP : PatsOK PATS) : Ext F_r72 31 0 3 :=
  (ext_split (ext_peel (fs := F_r72) (p := 31) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r72) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n61 hP, n62 hP, n63 hP, n64 hP]) (by decide)) (runV hP R_r72 c_w65.down (by decide) (by decide)))

private def F_r77 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 3), (17, 4), (23, 1)]
private def I_r77 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r77)
private def V_r77 : PLift (RootS F_r77 F_r77 I_r77 = true) := ⟨by decide +kernel⟩
noncomputable def F_r78 : List (ℕ × ℕ) := F_r77 ++ [(29, 1)]
noncomputable def I_r78 : List (ℕ × ℕ) := mch I_r77 29 1
private theorem R_r78 : VR F_r78 I_r78 := vr_d (vr_root V_r77.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w66 : PLift (GW 3 F_r78 31 0 I_r78 [] = true) := ⟨by decide +kernel⟩
private lemma n66 (hP : PatsOK PATS) : Ext F_r78 31 0 3 :=
  (runV hP R_r78 c_w66.down (by decide) (by decide))

private def F_r79 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 3), (17, 5), (23, 1)]
private def I_r79 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r79)
private def V_r79 : PLift (RootS F_r79 F_r79 I_r79 = true) := ⟨by decide +kernel⟩
noncomputable def F_r80 : List (ℕ × ℕ) := F_r79 ++ [(29, 1)]
noncomputable def I_r80 : List (ℕ × ℕ) := mch I_r79 29 1
private theorem R_r80 : VR F_r80 I_r80 := vr_d (vr_root V_r79.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w67 : PLift (GW 3 F_r80 31 0 I_r80 [] = true) := ⟨by decide +kernel⟩
private lemma n67 (hP : PatsOK PATS) : Ext F_r80 31 0 3 :=
  (runV hP R_r80 c_w67.down (by decide) (by decide))

private def F_r81 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 3), (17, 6)]
private def I_r81 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r81)
private def V_r81 : PLift (RootS F_r81 F_r81 I_r81 = true) := ⟨by decide +kernel⟩
noncomputable def F_r82 : List (ℕ × ℕ) := F_r81 ++ [(23, 1)]
noncomputable def I_r82 : List (ℕ × ℕ) := mch I_r81 23 1
private theorem R_r82 : VR F_r82 I_r82 := vr_d (vr_root V_r81.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r83 : List (ℕ × ℕ) := F_r82 ++ [(29, 1)]
noncomputable def I_r83 : List (ℕ × ℕ) := mch I_r82 29 1
private theorem R_r83 : VR F_r83 I_r83 := vr_d R_r82 pq29 (by decide +kernel) (by decide) rfl
private def c_w68 : PLift (GW 3 F_r83 31 0 I_r83 [] = true) := ⟨by decide +kernel⟩
private lemma n68 (hP : PatsOK PATS) : Ext F_r83 31 0 3 :=
  (runV hP R_r83 c_w68.down (by decide) (by decide))

private def F_r84 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 3), (17, 7)]
private def I_r84 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r84)
private def V_r84 : PLift (RootS F_r84 F_r84 I_r84 = true) := ⟨by decide +kernel⟩
noncomputable def F_r85 : List (ℕ × ℕ) := F_r84 ++ [(23, 1)]
noncomputable def I_r85 : List (ℕ × ℕ) := mch I_r84 23 1
private theorem R_r85 : VR F_r85 I_r85 := vr_d (vr_root V_r84.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r86 : List (ℕ × ℕ) := F_r85 ++ [(29, 1)]
noncomputable def I_r86 : List (ℕ × ℕ) := mch I_r85 29 1
private theorem R_r86 : VR F_r86 I_r86 := vr_d R_r85 pq29 (by decide +kernel) (by decide) rfl
private def c_w69 : PLift (GW 3 F_r86 31 0 I_r86 [] = true) := ⟨by decide +kernel⟩
private lemma n69 (hP : PatsOK PATS) : Ext F_r86 31 0 3 :=
  (runV hP R_r86 c_w69.down (by decide) (by decide))

private def F_r87 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 4), (17, 1), (23, 1), (29, 1)]
private def I_r87 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r87)
private def V_r87 : PLift (RootS F_r87 F_r87 I_r87 = true) := ⟨by decide +kernel⟩
noncomputable def F_r88 : List (ℕ × ℕ) := F_r87 ++ [(31, 1)]
noncomputable def I_r88 : List (ℕ × ℕ) := mch I_r87 31 1
private theorem R_r88 : VR F_r88 I_r88 := vr_d (vr_root V_r87.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w70 : PLift (GW 2 F_r88 33 0 I_r88 [] = true) := ⟨by decide +kernel⟩
private lemma n70 (hP : PatsOK PATS) : Ext F_r88 33 0 2 :=
  (runV hP R_r88 c_w70.down (by decide) (by decide))

noncomputable def F_r89 : List (ℕ × ℕ) := F_r87 ++ [(31, 2)]
noncomputable def I_r89 : List (ℕ × ℕ) := mch I_r87 31 2
private theorem R_r89 : VR F_r89 I_r89 := vr_d (vr_root V_r87.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w71 : PLift (GW 2 F_r89 33 0 I_r89 [] = true) := ⟨by decide +kernel⟩
private lemma n71 (hP : PatsOK PATS) : Ext F_r89 33 0 2 :=
  (runV hP R_r89 c_w71.down (by decide) (by decide))

noncomputable def F_r90 : List (ℕ × ℕ) := F_r87 ++ [(31, 3)]
noncomputable def I_r90 : List (ℕ × ℕ) := mch I_r87 31 3
private theorem R_r90 : VR F_r90 I_r90 := vr_d (vr_root V_r87.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w72 : PLift (GW 2 F_r90 33 0 I_r90 [] = true) := ⟨by decide +kernel⟩
private lemma n72 (hP : PatsOK PATS) : Ext F_r90 33 0 2 :=
  (runV hP R_r90 c_w72.down (by decide) (by decide))

noncomputable def F_r91 : List (ℕ × ℕ) := F_r87 ++ [(31, 4)]
noncomputable def I_r91 : List (ℕ × ℕ) := mch I_r87 31 4
private theorem R_r91 : VR F_r91 I_r91 := vr_d (vr_root V_r87.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w73 : PLift (GW 2 F_r91 33 0 I_r91 [] = true) := ⟨by decide +kernel⟩
private lemma n73 (hP : PatsOK PATS) : Ext F_r91 33 0 2 :=
  (runV hP R_r91 c_w73.down (by decide) (by decide))

noncomputable def F_r92 : List (ℕ × ℕ) := F_r87 ++ [(31, 5)]
noncomputable def I_r92 : List (ℕ × ℕ) := mch I_r87 31 5
private theorem R_r92 : VR F_r92 I_r92 := vr_d (vr_root V_r87.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w74 : PLift (GW 2 F_r92 33 0 I_r92 [] = true) := ⟨by decide +kernel⟩
private lemma n74 (hP : PatsOK PATS) : Ext F_r92 33 0 2 :=
  (runV hP R_r92 c_w74.down (by decide) (by decide))

private def c_w75 : PLift (GW 3 F_r87 33 0 I_r87 [] = true) := ⟨by decide +kernel⟩
private lemma n75 (hP : PatsOK PATS) : Ext F_r87 31 0 3 :=
  (ext_split (ext_peel (fs := F_r87) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r87) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n70 hP, n71 hP, n72 hP, n73 hP, n74 hP]) (by decide)) (runS hP V_r87.down c_w75.down (by decide) (by decide)))

private def F_r93 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 4), (17, 2), (23, 1)]
private def I_r93 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r93)
private def V_r93 : PLift (RootS F_r93 F_r93 I_r93 = true) := ⟨by decide +kernel⟩
noncomputable def F_r94 : List (ℕ × ℕ) := F_r93 ++ [(29, 1)]
noncomputable def I_r94 : List (ℕ × ℕ) := mch I_r93 29 1
private theorem R_r94 : VR F_r94 I_r94 := vr_d (vr_root V_r93.down) pq29 (by decide +kernel) (by decide) rfl
noncomputable def F_r95 : List (ℕ × ℕ) := F_r94 ++ [(31, 1)]
noncomputable def I_r95 : List (ℕ × ℕ) := mch I_r94 31 1
private theorem R_r95 : VR F_r95 I_r95 := vr_d R_r94 pq31 (by decide +kernel) (by decide) rfl
private def c_w76 : PLift (GW 2 F_r95 33 0 I_r95 [] = true) := ⟨by decide +kernel⟩
private lemma n76 (hP : PatsOK PATS) : Ext F_r95 33 0 2 :=
  (runV hP R_r95 c_w76.down (by decide) (by decide))

noncomputable def F_r96 : List (ℕ × ℕ) := F_r94 ++ [(31, 2)]
noncomputable def I_r96 : List (ℕ × ℕ) := mch I_r94 31 2
private theorem R_r96 : VR F_r96 I_r96 := vr_d R_r94 pq31 (by decide +kernel) (by decide) rfl
private def c_w77 : PLift (GW 2 F_r96 33 0 I_r96 [] = true) := ⟨by decide +kernel⟩
private lemma n77 (hP : PatsOK PATS) : Ext F_r96 33 0 2 :=
  (runV hP R_r96 c_w77.down (by decide) (by decide))

noncomputable def F_r97 : List (ℕ × ℕ) := F_r94 ++ [(31, 3)]
noncomputable def I_r97 : List (ℕ × ℕ) := mch I_r94 31 3
private theorem R_r97 : VR F_r97 I_r97 := vr_d R_r94 pq31 (by decide +kernel) (by decide) rfl
private def c_w78 : PLift (GW 2 F_r97 33 0 I_r97 [] = true) := ⟨by decide +kernel⟩
private lemma n78 (hP : PatsOK PATS) : Ext F_r97 33 0 2 :=
  (runV hP R_r97 c_w78.down (by decide) (by decide))

noncomputable def F_r98 : List (ℕ × ℕ) := F_r94 ++ [(31, 4)]
noncomputable def I_r98 : List (ℕ × ℕ) := mch I_r94 31 4
private theorem R_r98 : VR F_r98 I_r98 := vr_d R_r94 pq31 (by decide +kernel) (by decide) rfl
private def c_w79 : PLift (GW 2 F_r98 33 0 I_r98 [] = true) := ⟨by decide +kernel⟩
private lemma n79 (hP : PatsOK PATS) : Ext F_r98 33 0 2 :=
  (runV hP R_r98 c_w79.down (by decide) (by decide))

private def c_w80 : PLift (GW 3 F_r94 33 0 I_r94 [] = true) := ⟨by decide +kernel⟩
private lemma n80 (hP : PatsOK PATS) : Ext F_r94 31 0 3 :=
  (ext_split (ext_peel (fs := F_r94) (p := 31) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r94) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n76 hP, n77 hP, n78 hP, n79 hP]) (by decide)) (runV hP R_r94 c_w80.down (by decide) (by decide)))

private def F_r99 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 4), (17, 3), (23, 1)]
private def I_r99 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r99)
private def V_r99 : PLift (RootS F_r99 F_r99 I_r99 = true) := ⟨by decide +kernel⟩
noncomputable def F_r100 : List (ℕ × ℕ) := F_r99 ++ [(29, 1)]
noncomputable def I_r100 : List (ℕ × ℕ) := mch I_r99 29 1
private theorem R_r100 : VR F_r100 I_r100 := vr_d (vr_root V_r99.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w81 : PLift (GW 3 F_r100 31 0 I_r100 [] = true) := ⟨by decide +kernel⟩
private lemma n81 (hP : PatsOK PATS) : Ext F_r100 31 0 3 :=
  (runV hP R_r100 c_w81.down (by decide) (by decide))

private def F_r101 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 4), (17, 4)]
private def I_r101 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r101)
private def V_r101 : PLift (RootS F_r101 F_r101 I_r101 = true) := ⟨by decide +kernel⟩
noncomputable def F_r102 : List (ℕ × ℕ) := F_r101 ++ [(23, 1)]
noncomputable def I_r102 : List (ℕ × ℕ) := mch I_r101 23 1
private theorem R_r102 : VR F_r102 I_r102 := vr_d (vr_root V_r101.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r103 : List (ℕ × ℕ) := F_r102 ++ [(29, 1)]
noncomputable def I_r103 : List (ℕ × ℕ) := mch I_r102 29 1
private theorem R_r103 : VR F_r103 I_r103 := vr_d R_r102 pq29 (by decide +kernel) (by decide) rfl
private def c_w82 : PLift (GW 3 F_r103 31 0 I_r103 [] = true) := ⟨by decide +kernel⟩
private lemma n82 (hP : PatsOK PATS) : Ext F_r103 31 0 3 :=
  (runV hP R_r103 c_w82.down (by decide) (by decide))

private def F_r104 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 4), (17, 5)]
private def I_r104 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r104)
private def V_r104 : PLift (RootS F_r104 F_r104 I_r104 = true) := ⟨by decide +kernel⟩
noncomputable def F_r105 : List (ℕ × ℕ) := F_r104 ++ [(23, 1)]
noncomputable def I_r105 : List (ℕ × ℕ) := mch I_r104 23 1
private theorem R_r105 : VR F_r105 I_r105 := vr_d (vr_root V_r104.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r106 : List (ℕ × ℕ) := F_r105 ++ [(29, 1)]
noncomputable def I_r106 : List (ℕ × ℕ) := mch I_r105 29 1
private theorem R_r106 : VR F_r106 I_r106 := vr_d R_r105 pq29 (by decide +kernel) (by decide) rfl
private def c_w83 : PLift (GW 3 F_r106 31 0 I_r106 [] = true) := ⟨by decide +kernel⟩
private lemma n83 (hP : PatsOK PATS) : Ext F_r106 31 0 3 :=
  (runV hP R_r106 c_w83.down (by decide) (by decide))

private def F_r107 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 4), (17, 6)]
private def I_r107 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r107)
private def V_r107 : PLift (RootS F_r107 F_r107 I_r107 = true) := ⟨by decide +kernel⟩
noncomputable def F_r108 : List (ℕ × ℕ) := F_r107 ++ [(23, 1)]
noncomputable def I_r108 : List (ℕ × ℕ) := mch I_r107 23 1
private theorem R_r108 : VR F_r108 I_r108 := vr_d (vr_root V_r107.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r109 : List (ℕ × ℕ) := F_r108 ++ [(29, 1)]
noncomputable def I_r109 : List (ℕ × ℕ) := mch I_r108 29 1
private theorem R_r109 : VR F_r109 I_r109 := vr_d R_r108 pq29 (by decide +kernel) (by decide) rfl
private def c_w84 : PLift (GW 3 F_r109 31 0 I_r109 [] = true) := ⟨by decide +kernel⟩
private lemma n84 (hP : PatsOK PATS) : Ext F_r109 31 0 3 :=
  (runV hP R_r109 c_w84.down (by decide) (by decide))

private def F_r110 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 5), (17, 1), (23, 1), (29, 1)]
private def I_r110 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r110)
private def V_r110 : PLift (RootS F_r110 F_r110 I_r110 = true) := ⟨by decide +kernel⟩
private def c_w85 : PLift (GW 3 F_r110 31 0 I_r110 [] = true) := ⟨by decide +kernel⟩
private lemma n85 (hP : PatsOK PATS) : Ext F_r110 31 0 3 :=
  (runS hP V_r110.down c_w85.down (by decide) (by decide))

private def F_r111 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 5), (17, 2), (23, 1)]
private def I_r111 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r111)
private def V_r111 : PLift (RootS F_r111 F_r111 I_r111 = true) := ⟨by decide +kernel⟩
noncomputable def F_r112 : List (ℕ × ℕ) := F_r111 ++ [(29, 1)]
noncomputable def I_r112 : List (ℕ × ℕ) := mch I_r111 29 1
private theorem R_r112 : VR F_r112 I_r112 := vr_d (vr_root V_r111.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w86 : PLift (GW 3 F_r112 31 0 I_r112 [] = true) := ⟨by decide +kernel⟩
private lemma n86 (hP : PatsOK PATS) : Ext F_r112 31 0 3 :=
  (runV hP R_r112 c_w86.down (by decide) (by decide))

private def F_r113 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 5), (17, 3), (23, 1)]
private def I_r113 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r113)
private def V_r113 : PLift (RootS F_r113 F_r113 I_r113 = true) := ⟨by decide +kernel⟩
noncomputable def F_r114 : List (ℕ × ℕ) := F_r113 ++ [(29, 1)]
noncomputable def I_r114 : List (ℕ × ℕ) := mch I_r113 29 1
private theorem R_r114 : VR F_r114 I_r114 := vr_d (vr_root V_r113.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w87 : PLift (GW 3 F_r114 31 0 I_r114 [] = true) := ⟨by decide +kernel⟩
private lemma n87 (hP : PatsOK PATS) : Ext F_r114 31 0 3 :=
  (runV hP R_r114 c_w87.down (by decide) (by decide))

private def F_r115 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 5), (17, 4)]
private def I_r115 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r115)
private def V_r115 : PLift (RootS F_r115 F_r115 I_r115 = true) := ⟨by decide +kernel⟩
noncomputable def F_r116 : List (ℕ × ℕ) := F_r115 ++ [(23, 1)]
noncomputable def I_r116 : List (ℕ × ℕ) := mch I_r115 23 1
private theorem R_r116 : VR F_r116 I_r116 := vr_d (vr_root V_r115.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r117 : List (ℕ × ℕ) := F_r116 ++ [(29, 1)]
noncomputable def I_r117 : List (ℕ × ℕ) := mch I_r116 29 1
private theorem R_r117 : VR F_r117 I_r117 := vr_d R_r116 pq29 (by decide +kernel) (by decide) rfl
private def c_w88 : PLift (GW 3 F_r117 31 0 I_r117 [] = true) := ⟨by decide +kernel⟩
private lemma n88 (hP : PatsOK PATS) : Ext F_r117 31 0 3 :=
  (runV hP R_r117 c_w88.down (by decide) (by decide))

private def F_r118 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 5), (17, 5)]
private def I_r118 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r118)
private def V_r118 : PLift (RootS F_r118 F_r118 I_r118 = true) := ⟨by decide +kernel⟩
noncomputable def F_r119 : List (ℕ × ℕ) := F_r118 ++ [(23, 1)]
noncomputable def I_r119 : List (ℕ × ℕ) := mch I_r118 23 1
private theorem R_r119 : VR F_r119 I_r119 := vr_d (vr_root V_r118.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r120 : List (ℕ × ℕ) := F_r119 ++ [(29, 1)]
noncomputable def I_r120 : List (ℕ × ℕ) := mch I_r119 29 1
private theorem R_r120 : VR F_r120 I_r120 := vr_d R_r119 pq29 (by decide +kernel) (by decide) rfl
private def c_w89 : PLift (GW 3 F_r120 31 0 I_r120 [] = true) := ⟨by decide +kernel⟩
private lemma n89 (hP : PatsOK PATS) : Ext F_r120 31 0 3 :=
  (runV hP R_r120 c_w89.down (by decide) (by decide))

private def F_r121 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 6), (17, 1), (23, 1)]
private def I_r121 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r121)
private def V_r121 : PLift (RootS F_r121 F_r121 I_r121 = true) := ⟨by decide +kernel⟩
noncomputable def F_r122 : List (ℕ × ℕ) := F_r121 ++ [(29, 1)]
noncomputable def I_r122 : List (ℕ × ℕ) := mch I_r121 29 1
private theorem R_r122 : VR F_r122 I_r122 := vr_d (vr_root V_r121.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w90 : PLift (GW 3 F_r122 31 0 I_r122 [] = true) := ⟨by decide +kernel⟩
private lemma n90 (hP : PatsOK PATS) : Ext F_r122 31 0 3 :=
  (runV hP R_r122 c_w90.down (by decide) (by decide))

private def F_r123 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 6), (17, 2), (23, 1)]
private def I_r123 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r123)
private def V_r123 : PLift (RootS F_r123 F_r123 I_r123 = true) := ⟨by decide +kernel⟩
noncomputable def F_r124 : List (ℕ × ℕ) := F_r123 ++ [(29, 1)]
noncomputable def I_r124 : List (ℕ × ℕ) := mch I_r123 29 1
private theorem R_r124 : VR F_r124 I_r124 := vr_d (vr_root V_r123.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w91 : PLift (GW 3 F_r124 31 0 I_r124 [] = true) := ⟨by decide +kernel⟩
private lemma n91 (hP : PatsOK PATS) : Ext F_r124 31 0 3 :=
  (runV hP R_r124 c_w91.down (by decide) (by decide))

private def F_r125 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 6), (17, 3)]
private def I_r125 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r125)
private def V_r125 : PLift (RootS F_r125 F_r125 I_r125 = true) := ⟨by decide +kernel⟩
noncomputable def F_r126 : List (ℕ × ℕ) := F_r125 ++ [(23, 1)]
noncomputable def I_r126 : List (ℕ × ℕ) := mch I_r125 23 1
private theorem R_r126 : VR F_r126 I_r126 := vr_d (vr_root V_r125.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r127 : List (ℕ × ℕ) := F_r126 ++ [(29, 1)]
noncomputable def I_r127 : List (ℕ × ℕ) := mch I_r126 29 1
private theorem R_r127 : VR F_r127 I_r127 := vr_d R_r126 pq29 (by decide +kernel) (by decide) rfl
private def c_w92 : PLift (GW 3 F_r127 31 0 I_r127 [] = true) := ⟨by decide +kernel⟩
private lemma n92 (hP : PatsOK PATS) : Ext F_r127 31 0 3 :=
  (runV hP R_r127 c_w92.down (by decide) (by decide))

private def F_r128 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 6), (17, 4)]
private def I_r128 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r128)
private def V_r128 : PLift (RootS F_r128 F_r128 I_r128 = true) := ⟨by decide +kernel⟩
noncomputable def F_r129 : List (ℕ × ℕ) := F_r128 ++ [(23, 1)]
noncomputable def I_r129 : List (ℕ × ℕ) := mch I_r128 23 1
private theorem R_r129 : VR F_r129 I_r129 := vr_d (vr_root V_r128.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r130 : List (ℕ × ℕ) := F_r129 ++ [(29, 1)]
noncomputable def I_r130 : List (ℕ × ℕ) := mch I_r129 29 1
private theorem R_r130 : VR F_r130 I_r130 := vr_d R_r129 pq29 (by decide +kernel) (by decide) rfl
private def c_w93 : PLift (GW 3 F_r130 31 0 I_r130 [] = true) := ⟨by decide +kernel⟩
private lemma n93 (hP : PatsOK PATS) : Ext F_r130 31 0 3 :=
  (runV hP R_r130 c_w93.down (by decide) (by decide))

private def F_r131 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 7), (17, 1), (23, 1)]
private def I_r131 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r131)
private def V_r131 : PLift (RootS F_r131 F_r131 I_r131 = true) := ⟨by decide +kernel⟩
noncomputable def F_r132 : List (ℕ × ℕ) := F_r131 ++ [(29, 1)]
noncomputable def I_r132 : List (ℕ × ℕ) := mch I_r131 29 1
private theorem R_r132 : VR F_r132 I_r132 := vr_d (vr_root V_r131.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w94 : PLift (GW 3 F_r132 31 0 I_r132 [] = true) := ⟨by decide +kernel⟩
private lemma n94 (hP : PatsOK PATS) : Ext F_r132 31 0 3 :=
  (runV hP R_r132 c_w94.down (by decide) (by decide))

private def F_r133 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 7), (17, 2), (23, 1)]
private def I_r133 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r133)
private def V_r133 : PLift (RootS F_r133 F_r133 I_r133 = true) := ⟨by decide +kernel⟩
noncomputable def F_r134 : List (ℕ × ℕ) := F_r133 ++ [(29, 1)]
noncomputable def I_r134 : List (ℕ × ℕ) := mch I_r133 29 1
private theorem R_r134 : VR F_r134 I_r134 := vr_d (vr_root V_r133.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w95 : PLift (GW 3 F_r134 31 0 I_r134 [] = true) := ⟨by decide +kernel⟩
private lemma n95 (hP : PatsOK PATS) : Ext F_r134 31 0 3 :=
  (runV hP R_r134 c_w95.down (by decide) (by decide))

private def F_r135 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 7), (17, 3)]
private def I_r135 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r135)
private def V_r135 : PLift (RootS F_r135 F_r135 I_r135 = true) := ⟨by decide +kernel⟩
noncomputable def F_r136 : List (ℕ × ℕ) := F_r135 ++ [(23, 1)]
noncomputable def I_r136 : List (ℕ × ℕ) := mch I_r135 23 1
private theorem R_r136 : VR F_r136 I_r136 := vr_d (vr_root V_r135.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r137 : List (ℕ × ℕ) := F_r136 ++ [(29, 1)]
noncomputable def I_r137 : List (ℕ × ℕ) := mch I_r136 29 1
private theorem R_r137 : VR F_r137 I_r137 := vr_d R_r136 pq29 (by decide +kernel) (by decide) rfl
private def c_w96 : PLift (GW 3 F_r137 31 0 I_r137 [] = true) := ⟨by decide +kernel⟩
private lemma n96 (hP : PatsOK PATS) : Ext F_r137 31 0 3 :=
  (runV hP R_r137 c_w96.down (by decide) (by decide))

private def F_r138 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 7), (17, 4)]
private def I_r138 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r138)
private def V_r138 : PLift (RootS F_r138 F_r138 I_r138 = true) := ⟨by decide +kernel⟩
noncomputable def F_r139 : List (ℕ × ℕ) := F_r138 ++ [(23, 1)]
noncomputable def I_r139 : List (ℕ × ℕ) := mch I_r138 23 1
private theorem R_r139 : VR F_r139 I_r139 := vr_d (vr_root V_r138.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r140 : List (ℕ × ℕ) := F_r139 ++ [(29, 1)]
noncomputable def I_r140 : List (ℕ × ℕ) := mch I_r139 29 1
private theorem R_r140 : VR F_r140 I_r140 := vr_d R_r139 pq29 (by decide +kernel) (by decide) rfl
private def c_w97 : PLift (GW 3 F_r140 31 0 I_r140 [] = true) := ⟨by decide +kernel⟩
private lemma n97 (hP : PatsOK PATS) : Ext F_r140 31 0 3 :=
  (runV hP R_r140 c_w97.down (by decide) (by decide))

private def F_r141 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 8), (17, 1), (23, 1)]
private def I_r141 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r141)
private def V_r141 : PLift (RootS F_r141 F_r141 I_r141 = true) := ⟨by decide +kernel⟩
noncomputable def F_r142 : List (ℕ × ℕ) := F_r141 ++ [(29, 1)]
noncomputable def I_r142 : List (ℕ × ℕ) := mch I_r141 29 1
private theorem R_r142 : VR F_r142 I_r142 := vr_d (vr_root V_r141.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w98 : PLift (GW 3 F_r142 31 0 I_r142 [] = true) := ⟨by decide +kernel⟩
private lemma n98 (hP : PatsOK PATS) : Ext F_r142 31 0 3 :=
  (runV hP R_r142 c_w98.down (by decide) (by decide))

private def F_r143 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 8), (17, 2)]
private def I_r143 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r143)
private def V_r143 : PLift (RootS F_r143 F_r143 I_r143 = true) := ⟨by decide +kernel⟩
noncomputable def F_r144 : List (ℕ × ℕ) := F_r143 ++ [(23, 1)]
noncomputable def I_r144 : List (ℕ × ℕ) := mch I_r143 23 1
private theorem R_r144 : VR F_r144 I_r144 := vr_d (vr_root V_r143.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r145 : List (ℕ × ℕ) := F_r144 ++ [(29, 1)]
noncomputable def I_r145 : List (ℕ × ℕ) := mch I_r144 29 1
private theorem R_r145 : VR F_r145 I_r145 := vr_d R_r144 pq29 (by decide +kernel) (by decide) rfl
private def c_w99 : PLift (GW 3 F_r145 31 0 I_r145 [] = true) := ⟨by decide +kernel⟩
private lemma n99 (hP : PatsOK PATS) : Ext F_r145 31 0 3 :=
  (runV hP R_r145 c_w99.down (by decide) (by decide))

private def F_r146 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 8), (17, 3)]
private def I_r146 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r146)
private def V_r146 : PLift (RootS F_r146 F_r146 I_r146 = true) := ⟨by decide +kernel⟩
noncomputable def F_r147 : List (ℕ × ℕ) := F_r146 ++ [(23, 1)]
noncomputable def I_r147 : List (ℕ × ℕ) := mch I_r146 23 1
private theorem R_r147 : VR F_r147 I_r147 := vr_d (vr_root V_r146.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r148 : List (ℕ × ℕ) := F_r147 ++ [(29, 1)]
noncomputable def I_r148 : List (ℕ × ℕ) := mch I_r147 29 1
private theorem R_r148 : VR F_r148 I_r148 := vr_d R_r147 pq29 (by decide +kernel) (by decide) rfl
private def c_w100 : PLift (GW 3 F_r148 31 0 I_r148 [] = true) := ⟨by decide +kernel⟩
private lemma n100 (hP : PatsOK PATS) : Ext F_r148 31 0 3 :=
  (runV hP R_r148 c_w100.down (by decide) (by decide))

private def F_r149 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 9), (17, 1), (23, 1)]
private def I_r149 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r149)
private def V_r149 : PLift (RootS F_r149 F_r149 I_r149 = true) := ⟨by decide +kernel⟩
noncomputable def F_r150 : List (ℕ × ℕ) := F_r149 ++ [(29, 1)]
noncomputable def I_r150 : List (ℕ × ℕ) := mch I_r149 29 1
private theorem R_r150 : VR F_r150 I_r150 := vr_d (vr_root V_r149.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w101 : PLift (GW 3 F_r150 31 0 I_r150 [] = true) := ⟨by decide +kernel⟩
private lemma n101 (hP : PatsOK PATS) : Ext F_r150 31 0 3 :=
  (runV hP R_r150 c_w101.down (by decide) (by decide))

private def F_r151 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 9), (17, 2)]
private def I_r151 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r151)
private def V_r151 : PLift (RootS F_r151 F_r151 I_r151 = true) := ⟨by decide +kernel⟩
noncomputable def F_r152 : List (ℕ × ℕ) := F_r151 ++ [(23, 1)]
noncomputable def I_r152 : List (ℕ × ℕ) := mch I_r151 23 1
private theorem R_r152 : VR F_r152 I_r152 := vr_d (vr_root V_r151.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r153 : List (ℕ × ℕ) := F_r152 ++ [(29, 1)]
noncomputable def I_r153 : List (ℕ × ℕ) := mch I_r152 29 1
private theorem R_r153 : VR F_r153 I_r153 := vr_d R_r152 pq29 (by decide +kernel) (by decide) rfl
private def c_w102 : PLift (GW 3 F_r153 31 0 I_r153 [] = true) := ⟨by decide +kernel⟩
private lemma n102 (hP : PatsOK PATS) : Ext F_r153 31 0 3 :=
  (runV hP R_r153 c_w102.down (by decide) (by decide))

private def F_r154 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 10), (17, 1), (23, 1)]
private def I_r154 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r154)
private def V_r154 : PLift (RootS F_r154 F_r154 I_r154 = true) := ⟨by decide +kernel⟩
noncomputable def F_r155 : List (ℕ × ℕ) := F_r154 ++ [(29, 1)]
noncomputable def I_r155 : List (ℕ × ℕ) := mch I_r154 29 1
private theorem R_r155 : VR F_r155 I_r155 := vr_d (vr_root V_r154.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w103 : PLift (GW 3 F_r155 31 0 I_r155 [] = true) := ⟨by decide +kernel⟩
private lemma n103 (hP : PatsOK PATS) : Ext F_r155 31 0 3 :=
  (runV hP R_r155 c_w103.down (by decide) (by decide))

private def F_r156 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 1), (17, 1), (23, 1), (29, 1)]
private def I_r156 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r156)
private def V_r156 : PLift (RootS F_r156 F_r156 I_r156 = true) := ⟨by decide +kernel⟩
noncomputable def F_r157 : List (ℕ × ℕ) := F_r156 ++ [(31, 1)]
noncomputable def I_r157 : List (ℕ × ℕ) := mch I_r156 31 1
private theorem R_r157 : VR F_r157 I_r157 := vr_d (vr_root V_r156.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w104 : PLift (GW 2 F_r157 33 821 I_r157 [] = true) := ⟨by decide +kernel⟩
private def c_w105 : PLift (GW 2 F_r157 821 0 I_r157 [] = true) := ⟨by decide +kernel⟩
private lemma n104 (hP : PatsOK PATS) : Ext F_r157 33 0 2 :=
  (ext_split (runV hP R_r157 c_w104.down (by decide) (by decide)) (runV hP R_r157 c_w105.down (by decide) (by decide)))

noncomputable def F_r158 : List (ℕ × ℕ) := F_r156 ++ [(31, 2)]
noncomputable def I_r158 : List (ℕ × ℕ) := mch I_r156 31 2
private theorem R_r158 : VR F_r158 I_r158 := vr_d (vr_root V_r156.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w106 : PLift (GW 2 F_r158 33 1865 I_r158 [] = true) := ⟨by decide +kernel⟩
private def c_w107 : PLift (GW 2 F_r158 1865 0 I_r158 [] = true) := ⟨by decide +kernel⟩
private lemma n105 (hP : PatsOK PATS) : Ext F_r158 33 0 2 :=
  (ext_split (runV hP R_r158 c_w106.down (by decide) (by decide)) (runV hP R_r158 c_w107.down (by decide) (by decide)))

noncomputable def F_r159 : List (ℕ × ℕ) := F_r156 ++ [(31, 3)]
noncomputable def I_r159 : List (ℕ × ℕ) := mch I_r156 31 3
private theorem R_r159 : VR F_r159 I_r159 := vr_d (vr_root V_r156.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w108 : PLift (GW 2 F_r159 33 2141 I_r159 [] = true) := ⟨by decide +kernel⟩
private def c_w109 : PLift (GW 2 F_r159 2141 0 I_r159 [] = true) := ⟨by decide +kernel⟩
private lemma n106 (hP : PatsOK PATS) : Ext F_r159 33 0 2 :=
  (ext_split (runV hP R_r159 c_w108.down (by decide) (by decide)) (runV hP R_r159 c_w109.down (by decide) (by decide)))

noncomputable def F_r160 : List (ℕ × ℕ) := F_r156 ++ [(31, 4)]
noncomputable def I_r160 : List (ℕ × ℕ) := mch I_r156 31 4
private theorem R_r160 : VR F_r160 I_r160 := vr_d (vr_root V_r156.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w110 : PLift (GW 2 F_r160 33 2153 I_r160 [] = true) := ⟨by decide +kernel⟩
private def c_w111 : PLift (GW 2 F_r160 2153 0 I_r160 [] = true) := ⟨by decide +kernel⟩
private lemma n107 (hP : PatsOK PATS) : Ext F_r160 33 0 2 :=
  (ext_split (runV hP R_r160 c_w110.down (by decide) (by decide)) (runV hP R_r160 c_w111.down (by decide) (by decide)))

noncomputable def F_r161 : List (ℕ × ℕ) := F_r156 ++ [(31, 5)]
noncomputable def I_r161 : List (ℕ × ℕ) := mch I_r156 31 5
private theorem R_r161 : VR F_r161 I_r161 := vr_d (vr_root V_r156.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w112 : PLift (GW 2 F_r161 33 0 I_r161 [] = true) := ⟨by decide +kernel⟩
private lemma n108 (hP : PatsOK PATS) : Ext F_r161 33 0 2 :=
  (runV hP R_r161 c_w112.down (by decide) (by decide))

noncomputable def F_r162 : List (ℕ × ℕ) := F_r156 ++ [(31, 6)]
noncomputable def I_r162 : List (ℕ × ℕ) := mch I_r156 31 6
private theorem R_r162 : VR F_r162 I_r162 := vr_d (vr_root V_r156.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w113 : PLift (GW 2 F_r162 33 0 I_r162 [] = true) := ⟨by decide +kernel⟩
private lemma n109 (hP : PatsOK PATS) : Ext F_r162 33 0 2 :=
  (runV hP R_r162 c_w113.down (by decide) (by decide))

noncomputable def F_r163 : List (ℕ × ℕ) := F_r156 ++ [(31, 7)]
noncomputable def I_r163 : List (ℕ × ℕ) := mch I_r156 31 7
private theorem R_r163 : VR F_r163 I_r163 := vr_d (vr_root V_r156.down) pq31 (by decide +kernel) (by decide) rfl
private def c_w114 : PLift (GW 2 F_r163 33 0 I_r163 [] = true) := ⟨by decide +kernel⟩
private lemma n110 (hP : PatsOK PATS) : Ext F_r163 33 0 2 :=
  (runV hP R_r163 c_w114.down (by decide) (by decide))

private def c_w115 : PLift (GW 3 F_r156 33 0 I_r156 [] = true) := ⟨by decide +kernel⟩
private lemma n111 (hP : PatsOK PATS) : Ext F_r156 31 0 3 :=
  (ext_split (ext_peel (fs := F_r156) (p := 31) (E := 7) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r156) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n104 hP, n105 hP, n106 hP, n107 hP, n108 hP, n109 hP, n110 hP]) (by decide)) (runS hP V_r156.down c_w115.down (by decide) (by decide)))

private def F_r164 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 1), (17, 2), (23, 1), (29, 1)]
private def I_r164 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r164)
private def V_r164 : PLift (RootS F_r164 F_r164 I_r164 = true) := ⟨by decide +kernel⟩
private def c_w116 : PLift (GW 3 F_r164 31 0 I_r164 [] = true) := ⟨by decide +kernel⟩
private lemma n112 (hP : PatsOK PATS) : Ext F_r164 31 0 3 :=
  (runS hP V_r164.down c_w116.down (by decide) (by decide))

private def F_r165 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 1), (17, 3), (23, 1), (29, 1)]
private def I_r165 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r165)
private def V_r165 : PLift (RootS F_r165 F_r165 I_r165 = true) := ⟨by decide +kernel⟩
private def c_w117 : PLift (GW 3 F_r165 31 0 I_r165 [] = true) := ⟨by decide +kernel⟩
private lemma n113 (hP : PatsOK PATS) : Ext F_r165 31 0 3 :=
  (runS hP V_r165.down c_w117.down (by decide) (by decide))

private def F_r166 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 1), (17, 4), (23, 1)]
private def I_r166 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r166)
private def V_r166 : PLift (RootS F_r166 F_r166 I_r166 = true) := ⟨by decide +kernel⟩
noncomputable def F_r167 : List (ℕ × ℕ) := F_r166 ++ [(29, 1)]
noncomputable def I_r167 : List (ℕ × ℕ) := mch I_r166 29 1
private theorem R_r167 : VR F_r167 I_r167 := vr_d (vr_root V_r166.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w118 : PLift (GW 3 F_r167 31 0 I_r167 [] = true) := ⟨by decide +kernel⟩
private lemma n114 (hP : PatsOK PATS) : Ext F_r167 31 0 3 :=
  (runV hP R_r167 c_w118.down (by decide) (by decide))

private def F_r168 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 1), (17, 5), (23, 1)]
private def I_r168 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r168)
private def V_r168 : PLift (RootS F_r168 F_r168 I_r168 = true) := ⟨by decide +kernel⟩
noncomputable def F_r169 : List (ℕ × ℕ) := F_r168 ++ [(29, 1)]
noncomputable def I_r169 : List (ℕ × ℕ) := mch I_r168 29 1
private theorem R_r169 : VR F_r169 I_r169 := vr_d (vr_root V_r168.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w119 : PLift (GW 3 F_r169 31 0 I_r169 [] = true) := ⟨by decide +kernel⟩
private lemma n115 (hP : PatsOK PATS) : Ext F_r169 31 0 3 :=
  (runV hP R_r169 c_w119.down (by decide) (by decide))

private def F_r170 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 1), (17, 6), (23, 1)]
private def I_r170 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r170)
private def V_r170 : PLift (RootS F_r170 F_r170 I_r170 = true) := ⟨by decide +kernel⟩
noncomputable def F_r171 : List (ℕ × ℕ) := F_r170 ++ [(29, 1)]
noncomputable def I_r171 : List (ℕ × ℕ) := mch I_r170 29 1
private theorem R_r171 : VR F_r171 I_r171 := vr_d (vr_root V_r170.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w120 : PLift (GW 3 F_r171 31 0 I_r171 [] = true) := ⟨by decide +kernel⟩
private lemma n116 (hP : PatsOK PATS) : Ext F_r171 31 0 3 :=
  (runV hP R_r171 c_w120.down (by decide) (by decide))

private def F_r172 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 1), (17, 7), (23, 1)]
private def I_r172 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r172)
private def V_r172 : PLift (RootS F_r172 F_r172 I_r172 = true) := ⟨by decide +kernel⟩
noncomputable def F_r173 : List (ℕ × ℕ) := F_r172 ++ [(29, 1)]
noncomputable def I_r173 : List (ℕ × ℕ) := mch I_r172 29 1
private theorem R_r173 : VR F_r173 I_r173 := vr_d (vr_root V_r172.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w121 : PLift (GW 3 F_r173 31 0 I_r173 [] = true) := ⟨by decide +kernel⟩
private lemma n117 (hP : PatsOK PATS) : Ext F_r173 31 0 3 :=
  (runV hP R_r173 c_w121.down (by decide) (by decide))

private def F_r174 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 1), (17, 8)]
private def I_r174 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r174)
private def V_r174 : PLift (RootS F_r174 F_r174 I_r174 = true) := ⟨by decide +kernel⟩
noncomputable def F_r175 : List (ℕ × ℕ) := F_r174 ++ [(23, 1)]
noncomputable def I_r175 : List (ℕ × ℕ) := mch I_r174 23 1
private theorem R_r175 : VR F_r175 I_r175 := vr_d (vr_root V_r174.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r176 : List (ℕ × ℕ) := F_r175 ++ [(29, 1)]
noncomputable def I_r176 : List (ℕ × ℕ) := mch I_r175 29 1
private theorem R_r176 : VR F_r176 I_r176 := vr_d R_r175 pq29 (by decide +kernel) (by decide) rfl
private def c_w122 : PLift (GW 3 F_r176 31 0 I_r176 [] = true) := ⟨by decide +kernel⟩
private lemma n118 (hP : PatsOK PATS) : Ext F_r176 31 0 3 :=
  (runV hP R_r176 c_w122.down (by decide) (by decide))

private def F_r177 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 2), (17, 1), (23, 1), (29, 1)]
private def I_r177 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r177)
private def V_r177 : PLift (RootS F_r177 F_r177 I_r177 = true) := ⟨by decide +kernel⟩
private def c_w123 : PLift (GW 3 F_r177 31 0 I_r177 [] = true) := ⟨by decide +kernel⟩
private lemma n119 (hP : PatsOK PATS) : Ext F_r177 31 0 3 :=
  (runS hP V_r177.down c_w123.down (by decide) (by decide))

private def F_r178 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 2), (17, 2), (23, 1)]
private def I_r178 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r178)
private def V_r178 : PLift (RootS F_r178 F_r178 I_r178 = true) := ⟨by decide +kernel⟩
noncomputable def F_r179 : List (ℕ × ℕ) := F_r178 ++ [(29, 1)]
noncomputable def I_r179 : List (ℕ × ℕ) := mch I_r178 29 1
private theorem R_r179 : VR F_r179 I_r179 := vr_d (vr_root V_r178.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w124 : PLift (GW 3 F_r179 31 0 I_r179 [] = true) := ⟨by decide +kernel⟩
private lemma n120 (hP : PatsOK PATS) : Ext F_r179 31 0 3 :=
  (runV hP R_r179 c_w124.down (by decide) (by decide))

private def F_r180 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 2), (17, 3), (23, 1)]
private def I_r180 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r180)
private def V_r180 : PLift (RootS F_r180 F_r180 I_r180 = true) := ⟨by decide +kernel⟩
noncomputable def F_r181 : List (ℕ × ℕ) := F_r180 ++ [(29, 1)]
noncomputable def I_r181 : List (ℕ × ℕ) := mch I_r180 29 1
private theorem R_r181 : VR F_r181 I_r181 := vr_d (vr_root V_r180.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w125 : PLift (GW 3 F_r181 31 0 I_r181 [] = true) := ⟨by decide +kernel⟩
private lemma n121 (hP : PatsOK PATS) : Ext F_r181 31 0 3 :=
  (runV hP R_r181 c_w125.down (by decide) (by decide))

private def F_r182 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 2), (17, 4), (23, 1)]
private def I_r182 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r182)
private def V_r182 : PLift (RootS F_r182 F_r182 I_r182 = true) := ⟨by decide +kernel⟩
noncomputable def F_r183 : List (ℕ × ℕ) := F_r182 ++ [(29, 1)]
noncomputable def I_r183 : List (ℕ × ℕ) := mch I_r182 29 1
private theorem R_r183 : VR F_r183 I_r183 := vr_d (vr_root V_r182.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w126 : PLift (GW 3 F_r183 31 0 I_r183 [] = true) := ⟨by decide +kernel⟩
private lemma n122 (hP : PatsOK PATS) : Ext F_r183 31 0 3 :=
  (runV hP R_r183 c_w126.down (by decide) (by decide))

private def F_r184 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 2), (17, 5)]
private def I_r184 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r184)
private def V_r184 : PLift (RootS F_r184 F_r184 I_r184 = true) := ⟨by decide +kernel⟩
noncomputable def F_r185 : List (ℕ × ℕ) := F_r184 ++ [(23, 1)]
noncomputable def I_r185 : List (ℕ × ℕ) := mch I_r184 23 1
private theorem R_r185 : VR F_r185 I_r185 := vr_d (vr_root V_r184.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r186 : List (ℕ × ℕ) := F_r185 ++ [(29, 1)]
noncomputable def I_r186 : List (ℕ × ℕ) := mch I_r185 29 1
private theorem R_r186 : VR F_r186 I_r186 := vr_d R_r185 pq29 (by decide +kernel) (by decide) rfl
private def c_w127 : PLift (GW 3 F_r186 31 0 I_r186 [] = true) := ⟨by decide +kernel⟩
private lemma n123 (hP : PatsOK PATS) : Ext F_r186 31 0 3 :=
  (runV hP R_r186 c_w127.down (by decide) (by decide))

private def F_r187 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 2), (17, 6)]
private def I_r187 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r187)
private def V_r187 : PLift (RootS F_r187 F_r187 I_r187 = true) := ⟨by decide +kernel⟩
noncomputable def F_r188 : List (ℕ × ℕ) := F_r187 ++ [(23, 1)]
noncomputable def I_r188 : List (ℕ × ℕ) := mch I_r187 23 1
private theorem R_r188 : VR F_r188 I_r188 := vr_d (vr_root V_r187.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r189 : List (ℕ × ℕ) := F_r188 ++ [(29, 1)]
noncomputable def I_r189 : List (ℕ × ℕ) := mch I_r188 29 1
private theorem R_r189 : VR F_r189 I_r189 := vr_d R_r188 pq29 (by decide +kernel) (by decide) rfl
private def c_w128 : PLift (GW 3 F_r189 31 0 I_r189 [] = true) := ⟨by decide +kernel⟩
private lemma n124 (hP : PatsOK PATS) : Ext F_r189 31 0 3 :=
  (runV hP R_r189 c_w128.down (by decide) (by decide))

private def F_r190 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 2), (17, 7)]
private def I_r190 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r190)
private def V_r190 : PLift (RootS F_r190 F_r190 I_r190 = true) := ⟨by decide +kernel⟩
noncomputable def F_r191 : List (ℕ × ℕ) := F_r190 ++ [(23, 1)]
noncomputable def I_r191 : List (ℕ × ℕ) := mch I_r190 23 1
private theorem R_r191 : VR F_r191 I_r191 := vr_d (vr_root V_r190.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r192 : List (ℕ × ℕ) := F_r191 ++ [(29, 1)]
noncomputable def I_r192 : List (ℕ × ℕ) := mch I_r191 29 1
private theorem R_r192 : VR F_r192 I_r192 := vr_d R_r191 pq29 (by decide +kernel) (by decide) rfl
private def c_w129 : PLift (GW 3 F_r192 31 0 I_r192 [] = true) := ⟨by decide +kernel⟩
private lemma n125 (hP : PatsOK PATS) : Ext F_r192 31 0 3 :=
  (runV hP R_r192 c_w129.down (by decide) (by decide))

private def F_r193 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 3), (17, 1), (23, 1), (29, 1)]
private def I_r193 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r193)
private def V_r193 : PLift (RootS F_r193 F_r193 I_r193 = true) := ⟨by decide +kernel⟩
private def c_w130 : PLift (GW 3 F_r193 31 0 I_r193 [] = true) := ⟨by decide +kernel⟩
private lemma n126 (hP : PatsOK PATS) : Ext F_r193 31 0 3 :=
  (runS hP V_r193.down c_w130.down (by decide) (by decide))

private def F_r194 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 3), (17, 2), (23, 1)]
private def I_r194 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r194)
private def V_r194 : PLift (RootS F_r194 F_r194 I_r194 = true) := ⟨by decide +kernel⟩
noncomputable def F_r195 : List (ℕ × ℕ) := F_r194 ++ [(29, 1)]
noncomputable def I_r195 : List (ℕ × ℕ) := mch I_r194 29 1
private theorem R_r195 : VR F_r195 I_r195 := vr_d (vr_root V_r194.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w131 : PLift (GW 3 F_r195 31 0 I_r195 [] = true) := ⟨by decide +kernel⟩
private lemma n127 (hP : PatsOK PATS) : Ext F_r195 31 0 3 :=
  (runV hP R_r195 c_w131.down (by decide) (by decide))

private def F_r196 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 3), (17, 3), (23, 1)]
private def I_r196 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r196)
private def V_r196 : PLift (RootS F_r196 F_r196 I_r196 = true) := ⟨by decide +kernel⟩
noncomputable def F_r197 : List (ℕ × ℕ) := F_r196 ++ [(29, 1)]
noncomputable def I_r197 : List (ℕ × ℕ) := mch I_r196 29 1
private theorem R_r197 : VR F_r197 I_r197 := vr_d (vr_root V_r196.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w132 : PLift (GW 3 F_r197 31 0 I_r197 [] = true) := ⟨by decide +kernel⟩
private lemma n128 (hP : PatsOK PATS) : Ext F_r197 31 0 3 :=
  (runV hP R_r197 c_w132.down (by decide) (by decide))

private def F_r198 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 3), (17, 4)]
private def I_r198 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r198)
private def V_r198 : PLift (RootS F_r198 F_r198 I_r198 = true) := ⟨by decide +kernel⟩
noncomputable def F_r199 : List (ℕ × ℕ) := F_r198 ++ [(23, 1)]
noncomputable def I_r199 : List (ℕ × ℕ) := mch I_r198 23 1
private theorem R_r199 : VR F_r199 I_r199 := vr_d (vr_root V_r198.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r200 : List (ℕ × ℕ) := F_r199 ++ [(29, 1)]
noncomputable def I_r200 : List (ℕ × ℕ) := mch I_r199 29 1
private theorem R_r200 : VR F_r200 I_r200 := vr_d R_r199 pq29 (by decide +kernel) (by decide) rfl
private def c_w133 : PLift (GW 3 F_r200 31 0 I_r200 [] = true) := ⟨by decide +kernel⟩
private lemma n129 (hP : PatsOK PATS) : Ext F_r200 31 0 3 :=
  (runV hP R_r200 c_w133.down (by decide) (by decide))

private def F_r201 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 3), (17, 5)]
private def I_r201 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r201)
private def V_r201 : PLift (RootS F_r201 F_r201 I_r201 = true) := ⟨by decide +kernel⟩
noncomputable def F_r202 : List (ℕ × ℕ) := F_r201 ++ [(23, 1)]
noncomputable def I_r202 : List (ℕ × ℕ) := mch I_r201 23 1
private theorem R_r202 : VR F_r202 I_r202 := vr_d (vr_root V_r201.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r203 : List (ℕ × ℕ) := F_r202 ++ [(29, 1)]
noncomputable def I_r203 : List (ℕ × ℕ) := mch I_r202 29 1
private theorem R_r203 : VR F_r203 I_r203 := vr_d R_r202 pq29 (by decide +kernel) (by decide) rfl
private def c_w134 : PLift (GW 3 F_r203 31 0 I_r203 [] = true) := ⟨by decide +kernel⟩
private lemma n130 (hP : PatsOK PATS) : Ext F_r203 31 0 3 :=
  (runV hP R_r203 c_w134.down (by decide) (by decide))

private def F_r204 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 3), (17, 6)]
private def I_r204 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r204)
private def V_r204 : PLift (RootS F_r204 F_r204 I_r204 = true) := ⟨by decide +kernel⟩
noncomputable def F_r205 : List (ℕ × ℕ) := F_r204 ++ [(23, 1)]
noncomputable def I_r205 : List (ℕ × ℕ) := mch I_r204 23 1
private theorem R_r205 : VR F_r205 I_r205 := vr_d (vr_root V_r204.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r206 : List (ℕ × ℕ) := F_r205 ++ [(29, 1)]
noncomputable def I_r206 : List (ℕ × ℕ) := mch I_r205 29 1
private theorem R_r206 : VR F_r206 I_r206 := vr_d R_r205 pq29 (by decide +kernel) (by decide) rfl
private def c_w135 : PLift (GW 3 F_r206 31 0 I_r206 [] = true) := ⟨by decide +kernel⟩
private lemma n131 (hP : PatsOK PATS) : Ext F_r206 31 0 3 :=
  (runV hP R_r206 c_w135.down (by decide) (by decide))

private def F_r207 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 4), (17, 1), (23, 1)]
private def I_r207 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r207)
private def V_r207 : PLift (RootS F_r207 F_r207 I_r207 = true) := ⟨by decide +kernel⟩
noncomputable def F_r208 : List (ℕ × ℕ) := F_r207 ++ [(29, 1)]
noncomputable def I_r208 : List (ℕ × ℕ) := mch I_r207 29 1
private theorem R_r208 : VR F_r208 I_r208 := vr_d (vr_root V_r207.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w136 : PLift (GW 3 F_r208 31 0 I_r208 [] = true) := ⟨by decide +kernel⟩
private lemma n132 (hP : PatsOK PATS) : Ext F_r208 31 0 3 :=
  (runV hP R_r208 c_w136.down (by decide) (by decide))

private def F_r209 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 4), (17, 2), (23, 1)]
private def I_r209 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r209)
private def V_r209 : PLift (RootS F_r209 F_r209 I_r209 = true) := ⟨by decide +kernel⟩
noncomputable def F_r210 : List (ℕ × ℕ) := F_r209 ++ [(29, 1)]
noncomputable def I_r210 : List (ℕ × ℕ) := mch I_r209 29 1
private theorem R_r210 : VR F_r210 I_r210 := vr_d (vr_root V_r209.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w137 : PLift (GW 3 F_r210 31 0 I_r210 [] = true) := ⟨by decide +kernel⟩
private lemma n133 (hP : PatsOK PATS) : Ext F_r210 31 0 3 :=
  (runV hP R_r210 c_w137.down (by decide) (by decide))

private def F_r211 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 4), (17, 3)]
private def I_r211 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r211)
private def V_r211 : PLift (RootS F_r211 F_r211 I_r211 = true) := ⟨by decide +kernel⟩
noncomputable def F_r212 : List (ℕ × ℕ) := F_r211 ++ [(23, 1)]
noncomputable def I_r212 : List (ℕ × ℕ) := mch I_r211 23 1
private theorem R_r212 : VR F_r212 I_r212 := vr_d (vr_root V_r211.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r213 : List (ℕ × ℕ) := F_r212 ++ [(29, 1)]
noncomputable def I_r213 : List (ℕ × ℕ) := mch I_r212 29 1
private theorem R_r213 : VR F_r213 I_r213 := vr_d R_r212 pq29 (by decide +kernel) (by decide) rfl
private def c_w138 : PLift (GW 3 F_r213 31 0 I_r213 [] = true) := ⟨by decide +kernel⟩
private lemma n134 (hP : PatsOK PATS) : Ext F_r213 31 0 3 :=
  (runV hP R_r213 c_w138.down (by decide) (by decide))

private def F_r214 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 4), (17, 4)]
private def I_r214 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r214)
private def V_r214 : PLift (RootS F_r214 F_r214 I_r214 = true) := ⟨by decide +kernel⟩
noncomputable def F_r215 : List (ℕ × ℕ) := F_r214 ++ [(23, 1)]
noncomputable def I_r215 : List (ℕ × ℕ) := mch I_r214 23 1
private theorem R_r215 : VR F_r215 I_r215 := vr_d (vr_root V_r214.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r216 : List (ℕ × ℕ) := F_r215 ++ [(29, 1)]
noncomputable def I_r216 : List (ℕ × ℕ) := mch I_r215 29 1
private theorem R_r216 : VR F_r216 I_r216 := vr_d R_r215 pq29 (by decide +kernel) (by decide) rfl
private def c_w139 : PLift (GW 3 F_r216 31 0 I_r216 [] = true) := ⟨by decide +kernel⟩
private lemma n135 (hP : PatsOK PATS) : Ext F_r216 31 0 3 :=
  (runV hP R_r216 c_w139.down (by decide) (by decide))

private def F_r217 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 4), (17, 5)]
private def I_r217 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r217)
private def V_r217 : PLift (RootS F_r217 F_r217 I_r217 = true) := ⟨by decide +kernel⟩
noncomputable def F_r218 : List (ℕ × ℕ) := F_r217 ++ [(23, 1)]
noncomputable def I_r218 : List (ℕ × ℕ) := mch I_r217 23 1
private theorem R_r218 : VR F_r218 I_r218 := vr_d (vr_root V_r217.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r219 : List (ℕ × ℕ) := F_r218 ++ [(29, 1)]
noncomputable def I_r219 : List (ℕ × ℕ) := mch I_r218 29 1
private theorem R_r219 : VR F_r219 I_r219 := vr_d R_r218 pq29 (by decide +kernel) (by decide) rfl
private def c_w140 : PLift (GW 3 F_r219 31 0 I_r219 [] = true) := ⟨by decide +kernel⟩
private lemma n136 (hP : PatsOK PATS) : Ext F_r219 31 0 3 :=
  (runV hP R_r219 c_w140.down (by decide) (by decide))

private def F_r220 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 5), (17, 1), (23, 1)]
private def I_r220 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r220)
private def V_r220 : PLift (RootS F_r220 F_r220 I_r220 = true) := ⟨by decide +kernel⟩
noncomputable def F_r221 : List (ℕ × ℕ) := F_r220 ++ [(29, 1)]
noncomputable def I_r221 : List (ℕ × ℕ) := mch I_r220 29 1
private theorem R_r221 : VR F_r221 I_r221 := vr_d (vr_root V_r220.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w141 : PLift (GW 3 F_r221 31 0 I_r221 [] = true) := ⟨by decide +kernel⟩
private lemma n137 (hP : PatsOK PATS) : Ext F_r221 31 0 3 :=
  (runV hP R_r221 c_w141.down (by decide) (by decide))

private def F_r222 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 5), (17, 2)]
private def I_r222 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r222)
private def V_r222 : PLift (RootS F_r222 F_r222 I_r222 = true) := ⟨by decide +kernel⟩
noncomputable def F_r223 : List (ℕ × ℕ) := F_r222 ++ [(23, 1)]
noncomputable def I_r223 : List (ℕ × ℕ) := mch I_r222 23 1
private theorem R_r223 : VR F_r223 I_r223 := vr_d (vr_root V_r222.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r224 : List (ℕ × ℕ) := F_r223 ++ [(29, 1)]
noncomputable def I_r224 : List (ℕ × ℕ) := mch I_r223 29 1
private theorem R_r224 : VR F_r224 I_r224 := vr_d R_r223 pq29 (by decide +kernel) (by decide) rfl
private def c_w142 : PLift (GW 3 F_r224 31 0 I_r224 [] = true) := ⟨by decide +kernel⟩
private lemma n138 (hP : PatsOK PATS) : Ext F_r224 31 0 3 :=
  (runV hP R_r224 c_w142.down (by decide) (by decide))

private def F_r225 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 5), (17, 3)]
private def I_r225 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r225)
private def V_r225 : PLift (RootS F_r225 F_r225 I_r225 = true) := ⟨by decide +kernel⟩
noncomputable def F_r226 : List (ℕ × ℕ) := F_r225 ++ [(23, 1)]
noncomputable def I_r226 : List (ℕ × ℕ) := mch I_r225 23 1
private theorem R_r226 : VR F_r226 I_r226 := vr_d (vr_root V_r225.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r227 : List (ℕ × ℕ) := F_r226 ++ [(29, 1)]
noncomputable def I_r227 : List (ℕ × ℕ) := mch I_r226 29 1
private theorem R_r227 : VR F_r227 I_r227 := vr_d R_r226 pq29 (by decide +kernel) (by decide) rfl
private def c_w143 : PLift (GW 3 F_r227 31 0 I_r227 [] = true) := ⟨by decide +kernel⟩
private lemma n139 (hP : PatsOK PATS) : Ext F_r227 31 0 3 :=
  (runV hP R_r227 c_w143.down (by decide) (by decide))

private def F_r228 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 5), (17, 4)]
private def I_r228 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r228)
private def V_r228 : PLift (RootS F_r228 F_r228 I_r228 = true) := ⟨by decide +kernel⟩
noncomputable def F_r229 : List (ℕ × ℕ) := F_r228 ++ [(23, 1)]
noncomputable def I_r229 : List (ℕ × ℕ) := mch I_r228 23 1
private theorem R_r229 : VR F_r229 I_r229 := vr_d (vr_root V_r228.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r230 : List (ℕ × ℕ) := F_r229 ++ [(29, 1)]
noncomputable def I_r230 : List (ℕ × ℕ) := mch I_r229 29 1
private theorem R_r230 : VR F_r230 I_r230 := vr_d R_r229 pq29 (by decide +kernel) (by decide) rfl
private def c_w144 : PLift (GW 3 F_r230 31 0 I_r230 [] = true) := ⟨by decide +kernel⟩
private lemma n140 (hP : PatsOK PATS) : Ext F_r230 31 0 3 :=
  (runV hP R_r230 c_w144.down (by decide) (by decide))

private def F_r231 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 5)]
private def I_r231 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r231)
private def V_r231 : PLift (RootS F_r231 F_r231 I_r231 = true) := ⟨by decide +kernel⟩
noncomputable def F_r232 : List (ℕ × ℕ) := F_r231 ++ [(17, 5)]
noncomputable def I_r232 : List (ℕ × ℕ) := mch I_r231 17 5
private theorem R_r232 : VR F_r232 I_r232 := vr_d (vr_root V_r231.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r233 : List (ℕ × ℕ) := F_r232 ++ [(23, 1)]
noncomputable def I_r233 : List (ℕ × ℕ) := mch I_r232 23 1
private theorem R_r233 : VR F_r233 I_r233 := vr_d R_r232 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r234 : List (ℕ × ℕ) := F_r233 ++ [(29, 1)]
noncomputable def I_r234 : List (ℕ × ℕ) := mch I_r233 29 1
private theorem R_r234 : VR F_r234 I_r234 := vr_d R_r233 pq29 (by decide +kernel) (by decide) rfl
private def c_w145 : PLift (GW 3 F_r234 31 0 I_r234 [] = true) := ⟨by decide +kernel⟩
private lemma n141 (hP : PatsOK PATS) : Ext F_r234 31 0 3 :=
  (runV hP R_r234 c_w145.down (by decide) (by decide))

private def F_r235 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 6), (17, 1), (23, 1)]
private def I_r235 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r235)
private def V_r235 : PLift (RootS F_r235 F_r235 I_r235 = true) := ⟨by decide +kernel⟩
noncomputable def F_r236 : List (ℕ × ℕ) := F_r235 ++ [(29, 1)]
noncomputable def I_r236 : List (ℕ × ℕ) := mch I_r235 29 1
private theorem R_r236 : VR F_r236 I_r236 := vr_d (vr_root V_r235.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w146 : PLift (GW 3 F_r236 31 0 I_r236 [] = true) := ⟨by decide +kernel⟩
private lemma n142 (hP : PatsOK PATS) : Ext F_r236 31 0 3 :=
  (runV hP R_r236 c_w146.down (by decide) (by decide))

private def F_r237 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 6), (17, 2)]
private def I_r237 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r237)
private def V_r237 : PLift (RootS F_r237 F_r237 I_r237 = true) := ⟨by decide +kernel⟩
noncomputable def F_r238 : List (ℕ × ℕ) := F_r237 ++ [(23, 1)]
noncomputable def I_r238 : List (ℕ × ℕ) := mch I_r237 23 1
private theorem R_r238 : VR F_r238 I_r238 := vr_d (vr_root V_r237.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r239 : List (ℕ × ℕ) := F_r238 ++ [(29, 1)]
noncomputable def I_r239 : List (ℕ × ℕ) := mch I_r238 29 1
private theorem R_r239 : VR F_r239 I_r239 := vr_d R_r238 pq29 (by decide +kernel) (by decide) rfl
private def c_w147 : PLift (GW 3 F_r239 31 0 I_r239 [] = true) := ⟨by decide +kernel⟩
private lemma n143 (hP : PatsOK PATS) : Ext F_r239 31 0 3 :=
  (runV hP R_r239 c_w147.down (by decide) (by decide))

private def F_r240 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 6), (17, 3)]
private def I_r240 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r240)
private def V_r240 : PLift (RootS F_r240 F_r240 I_r240 = true) := ⟨by decide +kernel⟩
noncomputable def F_r241 : List (ℕ × ℕ) := F_r240 ++ [(23, 1)]
noncomputable def I_r241 : List (ℕ × ℕ) := mch I_r240 23 1
private theorem R_r241 : VR F_r241 I_r241 := vr_d (vr_root V_r240.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r242 : List (ℕ × ℕ) := F_r241 ++ [(29, 1)]
noncomputable def I_r242 : List (ℕ × ℕ) := mch I_r241 29 1
private theorem R_r242 : VR F_r242 I_r242 := vr_d R_r241 pq29 (by decide +kernel) (by decide) rfl
private def c_w148 : PLift (GW 3 F_r242 31 0 I_r242 [] = true) := ⟨by decide +kernel⟩
private lemma n144 (hP : PatsOK PATS) : Ext F_r242 31 0 3 :=
  (runV hP R_r242 c_w148.down (by decide) (by decide))

private def F_r243 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 6)]
private def I_r243 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r243)
private def V_r243 : PLift (RootS F_r243 F_r243 I_r243 = true) := ⟨by decide +kernel⟩
noncomputable def F_r244 : List (ℕ × ℕ) := F_r243 ++ [(17, 4)]
noncomputable def I_r244 : List (ℕ × ℕ) := mch I_r243 17 4
private theorem R_r244 : VR F_r244 I_r244 := vr_d (vr_root V_r243.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r245 : List (ℕ × ℕ) := F_r244 ++ [(23, 1)]
noncomputable def I_r245 : List (ℕ × ℕ) := mch I_r244 23 1
private theorem R_r245 : VR F_r245 I_r245 := vr_d R_r244 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r246 : List (ℕ × ℕ) := F_r245 ++ [(29, 1)]
noncomputable def I_r246 : List (ℕ × ℕ) := mch I_r245 29 1
private theorem R_r246 : VR F_r246 I_r246 := vr_d R_r245 pq29 (by decide +kernel) (by decide) rfl
private def c_w149 : PLift (GW 3 F_r246 31 0 I_r246 [] = true) := ⟨by decide +kernel⟩
private lemma n145 (hP : PatsOK PATS) : Ext F_r246 31 0 3 :=
  (runV hP R_r246 c_w149.down (by decide) (by decide))

private def F_r247 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 7), (17, 1), (23, 1)]
private def I_r247 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r247)
private def V_r247 : PLift (RootS F_r247 F_r247 I_r247 = true) := ⟨by decide +kernel⟩
noncomputable def F_r248 : List (ℕ × ℕ) := F_r247 ++ [(29, 1)]
noncomputable def I_r248 : List (ℕ × ℕ) := mch I_r247 29 1
private theorem R_r248 : VR F_r248 I_r248 := vr_d (vr_root V_r247.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w150 : PLift (GW 3 F_r248 31 0 I_r248 [] = true) := ⟨by decide +kernel⟩
private lemma n146 (hP : PatsOK PATS) : Ext F_r248 31 0 3 :=
  (runV hP R_r248 c_w150.down (by decide) (by decide))

private def F_r249 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 7), (17, 2)]
private def I_r249 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r249)
private def V_r249 : PLift (RootS F_r249 F_r249 I_r249 = true) := ⟨by decide +kernel⟩
noncomputable def F_r250 : List (ℕ × ℕ) := F_r249 ++ [(23, 1)]
noncomputable def I_r250 : List (ℕ × ℕ) := mch I_r249 23 1
private theorem R_r250 : VR F_r250 I_r250 := vr_d (vr_root V_r249.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r251 : List (ℕ × ℕ) := F_r250 ++ [(29, 1)]
noncomputable def I_r251 : List (ℕ × ℕ) := mch I_r250 29 1
private theorem R_r251 : VR F_r251 I_r251 := vr_d R_r250 pq29 (by decide +kernel) (by decide) rfl
private def c_w151 : PLift (GW 3 F_r251 31 0 I_r251 [] = true) := ⟨by decide +kernel⟩
private lemma n147 (hP : PatsOK PATS) : Ext F_r251 31 0 3 :=
  (runV hP R_r251 c_w151.down (by decide) (by decide))

private def F_r252 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 7), (17, 3)]
private def I_r252 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r252)
private def V_r252 : PLift (RootS F_r252 F_r252 I_r252 = true) := ⟨by decide +kernel⟩
noncomputable def F_r253 : List (ℕ × ℕ) := F_r252 ++ [(23, 1)]
noncomputable def I_r253 : List (ℕ × ℕ) := mch I_r252 23 1
private theorem R_r253 : VR F_r253 I_r253 := vr_d (vr_root V_r252.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r254 : List (ℕ × ℕ) := F_r253 ++ [(29, 1)]
noncomputable def I_r254 : List (ℕ × ℕ) := mch I_r253 29 1
private theorem R_r254 : VR F_r254 I_r254 := vr_d R_r253 pq29 (by decide +kernel) (by decide) rfl
private def c_w152 : PLift (GW 3 F_r254 31 0 I_r254 [] = true) := ⟨by decide +kernel⟩
private lemma n148 (hP : PatsOK PATS) : Ext F_r254 31 0 3 :=
  (runV hP R_r254 c_w152.down (by decide) (by decide))

private def F_r255 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 8), (17, 1)]
private def I_r255 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r255)
private def V_r255 : PLift (RootS F_r255 F_r255 I_r255 = true) := ⟨by decide +kernel⟩
noncomputable def F_r256 : List (ℕ × ℕ) := F_r255 ++ [(23, 1)]
noncomputable def I_r256 : List (ℕ × ℕ) := mch I_r255 23 1
private theorem R_r256 : VR F_r256 I_r256 := vr_d (vr_root V_r255.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r257 : List (ℕ × ℕ) := F_r256 ++ [(29, 1)]
noncomputable def I_r257 : List (ℕ × ℕ) := mch I_r256 29 1
private theorem R_r257 : VR F_r257 I_r257 := vr_d R_r256 pq29 (by decide +kernel) (by decide) rfl
private def c_w153 : PLift (GW 3 F_r257 31 0 I_r257 [] = true) := ⟨by decide +kernel⟩
private lemma n149 (hP : PatsOK PATS) : Ext F_r257 31 0 3 :=
  (runV hP R_r257 c_w153.down (by decide) (by decide))

private def F_r258 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 8), (17, 2)]
private def I_r258 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r258)
private def V_r258 : PLift (RootS F_r258 F_r258 I_r258 = true) := ⟨by decide +kernel⟩
noncomputable def F_r259 : List (ℕ × ℕ) := F_r258 ++ [(23, 1)]
noncomputable def I_r259 : List (ℕ × ℕ) := mch I_r258 23 1
private theorem R_r259 : VR F_r259 I_r259 := vr_d (vr_root V_r258.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r260 : List (ℕ × ℕ) := F_r259 ++ [(29, 1)]
noncomputable def I_r260 : List (ℕ × ℕ) := mch I_r259 29 1
private theorem R_r260 : VR F_r260 I_r260 := vr_d R_r259 pq29 (by decide +kernel) (by decide) rfl
private def c_w154 : PLift (GW 3 F_r260 31 0 I_r260 [] = true) := ⟨by decide +kernel⟩
private lemma n150 (hP : PatsOK PATS) : Ext F_r260 31 0 3 :=
  (runV hP R_r260 c_w154.down (by decide) (by decide))

private def F_r261 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 9), (17, 1)]
private def I_r261 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r261)
private def V_r261 : PLift (RootS F_r261 F_r261 I_r261 = true) := ⟨by decide +kernel⟩
noncomputable def F_r262 : List (ℕ × ℕ) := F_r261 ++ [(23, 1)]
noncomputable def I_r262 : List (ℕ × ℕ) := mch I_r261 23 1
private theorem R_r262 : VR F_r262 I_r262 := vr_d (vr_root V_r261.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r263 : List (ℕ × ℕ) := F_r262 ++ [(29, 1)]
noncomputable def I_r263 : List (ℕ × ℕ) := mch I_r262 29 1
private theorem R_r263 : VR F_r263 I_r263 := vr_d R_r262 pq29 (by decide +kernel) (by decide) rfl
private def c_w155 : PLift (GW 3 F_r263 31 0 I_r263 [] = true) := ⟨by decide +kernel⟩
private lemma n151 (hP : PatsOK PATS) : Ext F_r263 31 0 3 :=
  (runV hP R_r263 c_w155.down (by decide) (by decide))

private def F_r264 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 1), (17, 1), (23, 1), (29, 1)]
private def I_r264 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r264)
private def V_r264 : PLift (RootS F_r264 F_r264 I_r264 = true) := ⟨by decide +kernel⟩
private def c_w156 : PLift (GW 3 F_r264 31 0 I_r264 [] = true) := ⟨by decide +kernel⟩
private lemma n152 (hP : PatsOK PATS) : Ext F_r264 31 0 3 :=
  (runS hP V_r264.down c_w156.down (by decide) (by decide))

private def F_r265 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 1), (17, 2), (23, 1), (29, 1)]
private def I_r265 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r265)
private def V_r265 : PLift (RootS F_r265 F_r265 I_r265 = true) := ⟨by decide +kernel⟩
private def c_w157 : PLift (GW 3 F_r265 31 0 I_r265 [] = true) := ⟨by decide +kernel⟩
private lemma n153 (hP : PatsOK PATS) : Ext F_r265 31 0 3 :=
  (runS hP V_r265.down c_w157.down (by decide) (by decide))

private def F_r266 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 1), (17, 3), (23, 1)]
private def I_r266 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r266)
private def V_r266 : PLift (RootS F_r266 F_r266 I_r266 = true) := ⟨by decide +kernel⟩
noncomputable def F_r267 : List (ℕ × ℕ) := F_r266 ++ [(29, 1)]
noncomputable def I_r267 : List (ℕ × ℕ) := mch I_r266 29 1
private theorem R_r267 : VR F_r267 I_r267 := vr_d (vr_root V_r266.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w158 : PLift (GW 3 F_r267 31 0 I_r267 [] = true) := ⟨by decide +kernel⟩
private lemma n154 (hP : PatsOK PATS) : Ext F_r267 31 0 3 :=
  (runV hP R_r267 c_w158.down (by decide) (by decide))

private def F_r268 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 1), (17, 4), (23, 1)]
private def I_r268 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r268)
private def V_r268 : PLift (RootS F_r268 F_r268 I_r268 = true) := ⟨by decide +kernel⟩
noncomputable def F_r269 : List (ℕ × ℕ) := F_r268 ++ [(29, 1)]
noncomputable def I_r269 : List (ℕ × ℕ) := mch I_r268 29 1
private theorem R_r269 : VR F_r269 I_r269 := vr_d (vr_root V_r268.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w159 : PLift (GW 3 F_r269 31 0 I_r269 [] = true) := ⟨by decide +kernel⟩
private lemma n155 (hP : PatsOK PATS) : Ext F_r269 31 0 3 :=
  (runV hP R_r269 c_w159.down (by decide) (by decide))

private def F_r270 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 1), (17, 5), (23, 1)]
private def I_r270 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r270)
private def V_r270 : PLift (RootS F_r270 F_r270 I_r270 = true) := ⟨by decide +kernel⟩
noncomputable def F_r271 : List (ℕ × ℕ) := F_r270 ++ [(29, 1)]
noncomputable def I_r271 : List (ℕ × ℕ) := mch I_r270 29 1
private theorem R_r271 : VR F_r271 I_r271 := vr_d (vr_root V_r270.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w160 : PLift (GW 3 F_r271 31 0 I_r271 [] = true) := ⟨by decide +kernel⟩
private lemma n156 (hP : PatsOK PATS) : Ext F_r271 31 0 3 :=
  (runV hP R_r271 c_w160.down (by decide) (by decide))

private def F_r272 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 1), (17, 6)]
private def I_r272 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r272)
private def V_r272 : PLift (RootS F_r272 F_r272 I_r272 = true) := ⟨by decide +kernel⟩
noncomputable def F_r273 : List (ℕ × ℕ) := F_r272 ++ [(23, 1)]
noncomputable def I_r273 : List (ℕ × ℕ) := mch I_r272 23 1
private theorem R_r273 : VR F_r273 I_r273 := vr_d (vr_root V_r272.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r274 : List (ℕ × ℕ) := F_r273 ++ [(29, 1)]
noncomputable def I_r274 : List (ℕ × ℕ) := mch I_r273 29 1
private theorem R_r274 : VR F_r274 I_r274 := vr_d R_r273 pq29 (by decide +kernel) (by decide) rfl
private def c_w161 : PLift (GW 3 F_r274 31 0 I_r274 [] = true) := ⟨by decide +kernel⟩
private lemma n157 (hP : PatsOK PATS) : Ext F_r274 31 0 3 :=
  (runV hP R_r274 c_w161.down (by decide) (by decide))

private def F_r275 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 1), (17, 7)]
private def I_r275 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r275)
private def V_r275 : PLift (RootS F_r275 F_r275 I_r275 = true) := ⟨by decide +kernel⟩
noncomputable def F_r276 : List (ℕ × ℕ) := F_r275 ++ [(23, 1)]
noncomputable def I_r276 : List (ℕ × ℕ) := mch I_r275 23 1
private theorem R_r276 : VR F_r276 I_r276 := vr_d (vr_root V_r275.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r277 : List (ℕ × ℕ) := F_r276 ++ [(29, 1)]
noncomputable def I_r277 : List (ℕ × ℕ) := mch I_r276 29 1
private theorem R_r277 : VR F_r277 I_r277 := vr_d R_r276 pq29 (by decide +kernel) (by decide) rfl
private def c_w162 : PLift (GW 3 F_r277 31 0 I_r277 [] = true) := ⟨by decide +kernel⟩
private lemma n158 (hP : PatsOK PATS) : Ext F_r277 31 0 3 :=
  (runV hP R_r277 c_w162.down (by decide) (by decide))

private def F_r278 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 2), (17, 1), (23, 1), (29, 1)]
private def I_r278 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r278)
private def V_r278 : PLift (RootS F_r278 F_r278 I_r278 = true) := ⟨by decide +kernel⟩
private def c_w163 : PLift (GW 3 F_r278 31 0 I_r278 [] = true) := ⟨by decide +kernel⟩
private lemma n159 (hP : PatsOK PATS) : Ext F_r278 31 0 3 :=
  (runS hP V_r278.down c_w163.down (by decide) (by decide))

private def F_r279 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 2), (17, 2), (23, 1)]
private def I_r279 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r279)
private def V_r279 : PLift (RootS F_r279 F_r279 I_r279 = true) := ⟨by decide +kernel⟩
noncomputable def F_r280 : List (ℕ × ℕ) := F_r279 ++ [(29, 1)]
noncomputable def I_r280 : List (ℕ × ℕ) := mch I_r279 29 1
private theorem R_r280 : VR F_r280 I_r280 := vr_d (vr_root V_r279.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w164 : PLift (GW 3 F_r280 31 0 I_r280 [] = true) := ⟨by decide +kernel⟩
private lemma n160 (hP : PatsOK PATS) : Ext F_r280 31 0 3 :=
  (runV hP R_r280 c_w164.down (by decide) (by decide))

private def F_r281 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 2), (17, 3), (23, 1)]
private def I_r281 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r281)
private def V_r281 : PLift (RootS F_r281 F_r281 I_r281 = true) := ⟨by decide +kernel⟩
noncomputable def F_r282 : List (ℕ × ℕ) := F_r281 ++ [(29, 1)]
noncomputable def I_r282 : List (ℕ × ℕ) := mch I_r281 29 1
private theorem R_r282 : VR F_r282 I_r282 := vr_d (vr_root V_r281.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w165 : PLift (GW 3 F_r282 31 0 I_r282 [] = true) := ⟨by decide +kernel⟩
private lemma n161 (hP : PatsOK PATS) : Ext F_r282 31 0 3 :=
  (runV hP R_r282 c_w165.down (by decide) (by decide))

private def F_r283 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 2), (17, 4)]
private def I_r283 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r283)
private def V_r283 : PLift (RootS F_r283 F_r283 I_r283 = true) := ⟨by decide +kernel⟩
noncomputable def F_r284 : List (ℕ × ℕ) := F_r283 ++ [(23, 1)]
noncomputable def I_r284 : List (ℕ × ℕ) := mch I_r283 23 1
private theorem R_r284 : VR F_r284 I_r284 := vr_d (vr_root V_r283.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r285 : List (ℕ × ℕ) := F_r284 ++ [(29, 1)]
noncomputable def I_r285 : List (ℕ × ℕ) := mch I_r284 29 1
private theorem R_r285 : VR F_r285 I_r285 := vr_d R_r284 pq29 (by decide +kernel) (by decide) rfl
private def c_w166 : PLift (GW 3 F_r285 31 0 I_r285 [] = true) := ⟨by decide +kernel⟩
private lemma n162 (hP : PatsOK PATS) : Ext F_r285 31 0 3 :=
  (runV hP R_r285 c_w166.down (by decide) (by decide))

private def F_r286 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 2), (17, 5)]
private def I_r286 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r286)
private def V_r286 : PLift (RootS F_r286 F_r286 I_r286 = true) := ⟨by decide +kernel⟩
noncomputable def F_r287 : List (ℕ × ℕ) := F_r286 ++ [(23, 1)]
noncomputable def I_r287 : List (ℕ × ℕ) := mch I_r286 23 1
private theorem R_r287 : VR F_r287 I_r287 := vr_d (vr_root V_r286.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r288 : List (ℕ × ℕ) := F_r287 ++ [(29, 1)]
noncomputable def I_r288 : List (ℕ × ℕ) := mch I_r287 29 1
private theorem R_r288 : VR F_r288 I_r288 := vr_d R_r287 pq29 (by decide +kernel) (by decide) rfl
private def c_w167 : PLift (GW 3 F_r288 31 0 I_r288 [] = true) := ⟨by decide +kernel⟩
private lemma n163 (hP : PatsOK PATS) : Ext F_r288 31 0 3 :=
  (runV hP R_r288 c_w167.down (by decide) (by decide))

private def F_r289 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 2), (17, 6)]
private def I_r289 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r289)
private def V_r289 : PLift (RootS F_r289 F_r289 I_r289 = true) := ⟨by decide +kernel⟩
noncomputable def F_r290 : List (ℕ × ℕ) := F_r289 ++ [(23, 1)]
noncomputable def I_r290 : List (ℕ × ℕ) := mch I_r289 23 1
private theorem R_r290 : VR F_r290 I_r290 := vr_d (vr_root V_r289.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r291 : List (ℕ × ℕ) := F_r290 ++ [(29, 1)]
noncomputable def I_r291 : List (ℕ × ℕ) := mch I_r290 29 1
private theorem R_r291 : VR F_r291 I_r291 := vr_d R_r290 pq29 (by decide +kernel) (by decide) rfl
private def c_w168 : PLift (GW 3 F_r291 31 0 I_r291 [] = true) := ⟨by decide +kernel⟩
private lemma n164 (hP : PatsOK PATS) : Ext F_r291 31 0 3 :=
  (runV hP R_r291 c_w168.down (by decide) (by decide))

private def F_r292 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 3), (17, 1), (23, 1)]
private def I_r292 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r292)
private def V_r292 : PLift (RootS F_r292 F_r292 I_r292 = true) := ⟨by decide +kernel⟩
noncomputable def F_r293 : List (ℕ × ℕ) := F_r292 ++ [(29, 1)]
noncomputable def I_r293 : List (ℕ × ℕ) := mch I_r292 29 1
private theorem R_r293 : VR F_r293 I_r293 := vr_d (vr_root V_r292.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w169 : PLift (GW 3 F_r293 31 0 I_r293 [] = true) := ⟨by decide +kernel⟩
private lemma n165 (hP : PatsOK PATS) : Ext F_r293 31 0 3 :=
  (runV hP R_r293 c_w169.down (by decide) (by decide))

private def F_r294 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 3), (17, 2), (23, 1)]
private def I_r294 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r294)
private def V_r294 : PLift (RootS F_r294 F_r294 I_r294 = true) := ⟨by decide +kernel⟩
noncomputable def F_r295 : List (ℕ × ℕ) := F_r294 ++ [(29, 1)]
noncomputable def I_r295 : List (ℕ × ℕ) := mch I_r294 29 1
private theorem R_r295 : VR F_r295 I_r295 := vr_d (vr_root V_r294.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w170 : PLift (GW 3 F_r295 31 0 I_r295 [] = true) := ⟨by decide +kernel⟩
private lemma n166 (hP : PatsOK PATS) : Ext F_r295 31 0 3 :=
  (runV hP R_r295 c_w170.down (by decide) (by decide))

private def F_r296 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 3), (17, 3)]
private def I_r296 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r296)
private def V_r296 : PLift (RootS F_r296 F_r296 I_r296 = true) := ⟨by decide +kernel⟩
noncomputable def F_r297 : List (ℕ × ℕ) := F_r296 ++ [(23, 1)]
noncomputable def I_r297 : List (ℕ × ℕ) := mch I_r296 23 1
private theorem R_r297 : VR F_r297 I_r297 := vr_d (vr_root V_r296.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r298 : List (ℕ × ℕ) := F_r297 ++ [(29, 1)]
noncomputable def I_r298 : List (ℕ × ℕ) := mch I_r297 29 1
private theorem R_r298 : VR F_r298 I_r298 := vr_d R_r297 pq29 (by decide +kernel) (by decide) rfl
private def c_w171 : PLift (GW 3 F_r298 31 0 I_r298 [] = true) := ⟨by decide +kernel⟩
private lemma n167 (hP : PatsOK PATS) : Ext F_r298 31 0 3 :=
  (runV hP R_r298 c_w171.down (by decide) (by decide))

private def F_r299 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 3), (17, 4)]
private def I_r299 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r299)
private def V_r299 : PLift (RootS F_r299 F_r299 I_r299 = true) := ⟨by decide +kernel⟩
noncomputable def F_r300 : List (ℕ × ℕ) := F_r299 ++ [(23, 1)]
noncomputable def I_r300 : List (ℕ × ℕ) := mch I_r299 23 1
private theorem R_r300 : VR F_r300 I_r300 := vr_d (vr_root V_r299.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r301 : List (ℕ × ℕ) := F_r300 ++ [(29, 1)]
noncomputable def I_r301 : List (ℕ × ℕ) := mch I_r300 29 1
private theorem R_r301 : VR F_r301 I_r301 := vr_d R_r300 pq29 (by decide +kernel) (by decide) rfl
private def c_w172 : PLift (GW 3 F_r301 31 0 I_r301 [] = true) := ⟨by decide +kernel⟩
private lemma n168 (hP : PatsOK PATS) : Ext F_r301 31 0 3 :=
  (runV hP R_r301 c_w172.down (by decide) (by decide))

private def F_r302 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 3), (17, 5)]
private def I_r302 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r302)
private def V_r302 : PLift (RootS F_r302 F_r302 I_r302 = true) := ⟨by decide +kernel⟩
noncomputable def F_r303 : List (ℕ × ℕ) := F_r302 ++ [(23, 1)]
noncomputable def I_r303 : List (ℕ × ℕ) := mch I_r302 23 1
private theorem R_r303 : VR F_r303 I_r303 := vr_d (vr_root V_r302.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r304 : List (ℕ × ℕ) := F_r303 ++ [(29, 1)]
noncomputable def I_r304 : List (ℕ × ℕ) := mch I_r303 29 1
private theorem R_r304 : VR F_r304 I_r304 := vr_d R_r303 pq29 (by decide +kernel) (by decide) rfl
private def c_w173 : PLift (GW 3 F_r304 31 0 I_r304 [] = true) := ⟨by decide +kernel⟩
private lemma n169 (hP : PatsOK PATS) : Ext F_r304 31 0 3 :=
  (runV hP R_r304 c_w173.down (by decide) (by decide))

private def F_r305 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 3)]
private def I_r305 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r305)
private def V_r305 : PLift (RootS F_r305 F_r305 I_r305 = true) := ⟨by decide +kernel⟩
noncomputable def F_r306 : List (ℕ × ℕ) := F_r305 ++ [(17, 6)]
noncomputable def I_r306 : List (ℕ × ℕ) := mch I_r305 17 6
private theorem R_r306 : VR F_r306 I_r306 := vr_d (vr_root V_r305.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r307 : List (ℕ × ℕ) := F_r306 ++ [(23, 1)]
noncomputable def I_r307 : List (ℕ × ℕ) := mch I_r306 23 1
private theorem R_r307 : VR F_r307 I_r307 := vr_d R_r306 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r308 : List (ℕ × ℕ) := F_r307 ++ [(29, 1)]
noncomputable def I_r308 : List (ℕ × ℕ) := mch I_r307 29 1
private theorem R_r308 : VR F_r308 I_r308 := vr_d R_r307 pq29 (by decide +kernel) (by decide) rfl
private def c_w174 : PLift (GW 3 F_r308 31 0 I_r308 [] = true) := ⟨by decide +kernel⟩
private lemma n170 (hP : PatsOK PATS) : Ext F_r308 31 0 3 :=
  (runV hP R_r308 c_w174.down (by decide) (by decide))

private def F_r309 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 4), (17, 1), (23, 1)]
private def I_r309 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r309)
private def V_r309 : PLift (RootS F_r309 F_r309 I_r309 = true) := ⟨by decide +kernel⟩
noncomputable def F_r310 : List (ℕ × ℕ) := F_r309 ++ [(29, 1)]
noncomputable def I_r310 : List (ℕ × ℕ) := mch I_r309 29 1
private theorem R_r310 : VR F_r310 I_r310 := vr_d (vr_root V_r309.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w175 : PLift (GW 3 F_r310 31 0 I_r310 [] = true) := ⟨by decide +kernel⟩
private lemma n171 (hP : PatsOK PATS) : Ext F_r310 31 0 3 :=
  (runV hP R_r310 c_w175.down (by decide) (by decide))

private def F_r311 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 4), (17, 2)]
private def I_r311 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r311)
private def V_r311 : PLift (RootS F_r311 F_r311 I_r311 = true) := ⟨by decide +kernel⟩
noncomputable def F_r312 : List (ℕ × ℕ) := F_r311 ++ [(23, 1)]
noncomputable def I_r312 : List (ℕ × ℕ) := mch I_r311 23 1
private theorem R_r312 : VR F_r312 I_r312 := vr_d (vr_root V_r311.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r313 : List (ℕ × ℕ) := F_r312 ++ [(29, 1)]
noncomputable def I_r313 : List (ℕ × ℕ) := mch I_r312 29 1
private theorem R_r313 : VR F_r313 I_r313 := vr_d R_r312 pq29 (by decide +kernel) (by decide) rfl
private def c_w176 : PLift (GW 3 F_r313 31 0 I_r313 [] = true) := ⟨by decide +kernel⟩
private lemma n172 (hP : PatsOK PATS) : Ext F_r313 31 0 3 :=
  (runV hP R_r313 c_w176.down (by decide) (by decide))

private def F_r314 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 4), (17, 3)]
private def I_r314 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r314)
private def V_r314 : PLift (RootS F_r314 F_r314 I_r314 = true) := ⟨by decide +kernel⟩
noncomputable def F_r315 : List (ℕ × ℕ) := F_r314 ++ [(23, 1)]
noncomputable def I_r315 : List (ℕ × ℕ) := mch I_r314 23 1
private theorem R_r315 : VR F_r315 I_r315 := vr_d (vr_root V_r314.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r316 : List (ℕ × ℕ) := F_r315 ++ [(29, 1)]
noncomputable def I_r316 : List (ℕ × ℕ) := mch I_r315 29 1
private theorem R_r316 : VR F_r316 I_r316 := vr_d R_r315 pq29 (by decide +kernel) (by decide) rfl
private def c_w177 : PLift (GW 3 F_r316 31 0 I_r316 [] = true) := ⟨by decide +kernel⟩
private lemma n173 (hP : PatsOK PATS) : Ext F_r316 31 0 3 :=
  (runV hP R_r316 c_w177.down (by decide) (by decide))

private def F_r317 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 4)]
private def I_r317 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r317)
private def V_r317 : PLift (RootS F_r317 F_r317 I_r317 = true) := ⟨by decide +kernel⟩
noncomputable def F_r318 : List (ℕ × ℕ) := F_r317 ++ [(17, 4)]
noncomputable def I_r318 : List (ℕ × ℕ) := mch I_r317 17 4
private theorem R_r318 : VR F_r318 I_r318 := vr_d (vr_root V_r317.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r319 : List (ℕ × ℕ) := F_r318 ++ [(23, 1)]
noncomputable def I_r319 : List (ℕ × ℕ) := mch I_r318 23 1
private theorem R_r319 : VR F_r319 I_r319 := vr_d R_r318 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r320 : List (ℕ × ℕ) := F_r319 ++ [(29, 1)]
noncomputable def I_r320 : List (ℕ × ℕ) := mch I_r319 29 1
private theorem R_r320 : VR F_r320 I_r320 := vr_d R_r319 pq29 (by decide +kernel) (by decide) rfl
private def c_w178 : PLift (GW 3 F_r320 31 0 I_r320 [] = true) := ⟨by decide +kernel⟩
private lemma n174 (hP : PatsOK PATS) : Ext F_r320 31 0 3 :=
  (runV hP R_r320 c_w178.down (by decide) (by decide))

noncomputable def F_r321 : List (ℕ × ℕ) := F_r317 ++ [(17, 5)]
noncomputable def I_r321 : List (ℕ × ℕ) := mch I_r317 17 5
private theorem R_r321 : VR F_r321 I_r321 := vr_d (vr_root V_r317.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r322 : List (ℕ × ℕ) := F_r321 ++ [(23, 1)]
noncomputable def I_r322 : List (ℕ × ℕ) := mch I_r321 23 1
private theorem R_r322 : VR F_r322 I_r322 := vr_d R_r321 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r323 : List (ℕ × ℕ) := F_r322 ++ [(29, 1)]
noncomputable def I_r323 : List (ℕ × ℕ) := mch I_r322 29 1
private theorem R_r323 : VR F_r323 I_r323 := vr_d R_r322 pq29 (by decide +kernel) (by decide) rfl
private def c_w179 : PLift (GW 3 F_r323 31 0 I_r323 [] = true) := ⟨by decide +kernel⟩
private lemma n175 (hP : PatsOK PATS) : Ext F_r323 31 0 3 :=
  (runV hP R_r323 c_w179.down (by decide) (by decide))

private def F_r324 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 5), (17, 1), (23, 1)]
private def I_r324 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r324)
private def V_r324 : PLift (RootS F_r324 F_r324 I_r324 = true) := ⟨by decide +kernel⟩
noncomputable def F_r325 : List (ℕ × ℕ) := F_r324 ++ [(29, 1)]
noncomputable def I_r325 : List (ℕ × ℕ) := mch I_r324 29 1
private theorem R_r325 : VR F_r325 I_r325 := vr_d (vr_root V_r324.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w180 : PLift (GW 3 F_r325 31 0 I_r325 [] = true) := ⟨by decide +kernel⟩
private lemma n176 (hP : PatsOK PATS) : Ext F_r325 31 0 3 :=
  (runV hP R_r325 c_w180.down (by decide) (by decide))

private def F_r326 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 5), (17, 2)]
private def I_r326 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r326)
private def V_r326 : PLift (RootS F_r326 F_r326 I_r326 = true) := ⟨by decide +kernel⟩
noncomputable def F_r327 : List (ℕ × ℕ) := F_r326 ++ [(23, 1)]
noncomputable def I_r327 : List (ℕ × ℕ) := mch I_r326 23 1
private theorem R_r327 : VR F_r327 I_r327 := vr_d (vr_root V_r326.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r328 : List (ℕ × ℕ) := F_r327 ++ [(29, 1)]
noncomputable def I_r328 : List (ℕ × ℕ) := mch I_r327 29 1
private theorem R_r328 : VR F_r328 I_r328 := vr_d R_r327 pq29 (by decide +kernel) (by decide) rfl
private def c_w181 : PLift (GW 3 F_r328 31 0 I_r328 [] = true) := ⟨by decide +kernel⟩
private lemma n177 (hP : PatsOK PATS) : Ext F_r328 31 0 3 :=
  (runV hP R_r328 c_w181.down (by decide) (by decide))

private def F_r329 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 5), (17, 3)]
private def I_r329 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r329)
private def V_r329 : PLift (RootS F_r329 F_r329 I_r329 = true) := ⟨by decide +kernel⟩
noncomputable def F_r330 : List (ℕ × ℕ) := F_r329 ++ [(23, 1)]
noncomputable def I_r330 : List (ℕ × ℕ) := mch I_r329 23 1
private theorem R_r330 : VR F_r330 I_r330 := vr_d (vr_root V_r329.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r331 : List (ℕ × ℕ) := F_r330 ++ [(29, 1)]
noncomputable def I_r331 : List (ℕ × ℕ) := mch I_r330 29 1
private theorem R_r331 : VR F_r331 I_r331 := vr_d R_r330 pq29 (by decide +kernel) (by decide) rfl
private def c_w182 : PLift (GW 3 F_r331 31 0 I_r331 [] = true) := ⟨by decide +kernel⟩
private lemma n178 (hP : PatsOK PATS) : Ext F_r331 31 0 3 :=
  (runV hP R_r331 c_w182.down (by decide) (by decide))

private def F_r332 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 5)]
private def I_r332 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r332)
private def V_r332 : PLift (RootS F_r332 F_r332 I_r332 = true) := ⟨by decide +kernel⟩
noncomputable def F_r333 : List (ℕ × ℕ) := F_r332 ++ [(17, 4)]
noncomputable def I_r333 : List (ℕ × ℕ) := mch I_r332 17 4
private theorem R_r333 : VR F_r333 I_r333 := vr_d (vr_root V_r332.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r334 : List (ℕ × ℕ) := F_r333 ++ [(23, 1)]
noncomputable def I_r334 : List (ℕ × ℕ) := mch I_r333 23 1
private theorem R_r334 : VR F_r334 I_r334 := vr_d R_r333 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r335 : List (ℕ × ℕ) := F_r334 ++ [(29, 1)]
noncomputable def I_r335 : List (ℕ × ℕ) := mch I_r334 29 1
private theorem R_r335 : VR F_r335 I_r335 := vr_d R_r334 pq29 (by decide +kernel) (by decide) rfl
private def c_w183 : PLift (GW 3 F_r335 31 0 I_r335 [] = true) := ⟨by decide +kernel⟩
private lemma n179 (hP : PatsOK PATS) : Ext F_r335 31 0 3 :=
  (runV hP R_r335 c_w183.down (by decide) (by decide))

private def F_r336 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 6), (17, 1)]
private def I_r336 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r336)
private def V_r336 : PLift (RootS F_r336 F_r336 I_r336 = true) := ⟨by decide +kernel⟩
noncomputable def F_r337 : List (ℕ × ℕ) := F_r336 ++ [(23, 1)]
noncomputable def I_r337 : List (ℕ × ℕ) := mch I_r336 23 1
private theorem R_r337 : VR F_r337 I_r337 := vr_d (vr_root V_r336.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r338 : List (ℕ × ℕ) := F_r337 ++ [(29, 1)]
noncomputable def I_r338 : List (ℕ × ℕ) := mch I_r337 29 1
private theorem R_r338 : VR F_r338 I_r338 := vr_d R_r337 pq29 (by decide +kernel) (by decide) rfl
private def c_w184 : PLift (GW 3 F_r338 31 0 I_r338 [] = true) := ⟨by decide +kernel⟩
private lemma n180 (hP : PatsOK PATS) : Ext F_r338 31 0 3 :=
  (runV hP R_r338 c_w184.down (by decide) (by decide))

private def F_r339 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 6), (17, 2)]
private def I_r339 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r339)
private def V_r339 : PLift (RootS F_r339 F_r339 I_r339 = true) := ⟨by decide +kernel⟩
noncomputable def F_r340 : List (ℕ × ℕ) := F_r339 ++ [(23, 1)]
noncomputable def I_r340 : List (ℕ × ℕ) := mch I_r339 23 1
private theorem R_r340 : VR F_r340 I_r340 := vr_d (vr_root V_r339.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r341 : List (ℕ × ℕ) := F_r340 ++ [(29, 1)]
noncomputable def I_r341 : List (ℕ × ℕ) := mch I_r340 29 1
private theorem R_r341 : VR F_r341 I_r341 := vr_d R_r340 pq29 (by decide +kernel) (by decide) rfl
private def c_w185 : PLift (GW 3 F_r341 31 0 I_r341 [] = true) := ⟨by decide +kernel⟩
private lemma n181 (hP : PatsOK PATS) : Ext F_r341 31 0 3 :=
  (runV hP R_r341 c_w185.down (by decide) (by decide))

private def F_r342 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 6)]
private def I_r342 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r342)
private def V_r342 : PLift (RootS F_r342 F_r342 I_r342 = true) := ⟨by decide +kernel⟩
noncomputable def F_r343 : List (ℕ × ℕ) := F_r342 ++ [(17, 3)]
noncomputable def I_r343 : List (ℕ × ℕ) := mch I_r342 17 3
private theorem R_r343 : VR F_r343 I_r343 := vr_d (vr_root V_r342.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r344 : List (ℕ × ℕ) := F_r343 ++ [(23, 1)]
noncomputable def I_r344 : List (ℕ × ℕ) := mch I_r343 23 1
private theorem R_r344 : VR F_r344 I_r344 := vr_d R_r343 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r345 : List (ℕ × ℕ) := F_r344 ++ [(29, 1)]
noncomputable def I_r345 : List (ℕ × ℕ) := mch I_r344 29 1
private theorem R_r345 : VR F_r345 I_r345 := vr_d R_r344 pq29 (by decide +kernel) (by decide) rfl
private def c_w186 : PLift (GW 3 F_r345 31 0 I_r345 [] = true) := ⟨by decide +kernel⟩
private lemma n182 (hP : PatsOK PATS) : Ext F_r345 31 0 3 :=
  (runV hP R_r345 c_w186.down (by decide) (by decide))

private def F_r346 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 7), (17, 1)]
private def I_r346 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r346)
private def V_r346 : PLift (RootS F_r346 F_r346 I_r346 = true) := ⟨by decide +kernel⟩
noncomputable def F_r347 : List (ℕ × ℕ) := F_r346 ++ [(23, 1)]
noncomputable def I_r347 : List (ℕ × ℕ) := mch I_r346 23 1
private theorem R_r347 : VR F_r347 I_r347 := vr_d (vr_root V_r346.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r348 : List (ℕ × ℕ) := F_r347 ++ [(29, 1)]
noncomputable def I_r348 : List (ℕ × ℕ) := mch I_r347 29 1
private theorem R_r348 : VR F_r348 I_r348 := vr_d R_r347 pq29 (by decide +kernel) (by decide) rfl
private def c_w187 : PLift (GW 3 F_r348 31 0 I_r348 [] = true) := ⟨by decide +kernel⟩
private lemma n183 (hP : PatsOK PATS) : Ext F_r348 31 0 3 :=
  (runV hP R_r348 c_w187.down (by decide) (by decide))

private def F_r349 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 7), (17, 2)]
private def I_r349 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r349)
private def V_r349 : PLift (RootS F_r349 F_r349 I_r349 = true) := ⟨by decide +kernel⟩
noncomputable def F_r350 : List (ℕ × ℕ) := F_r349 ++ [(23, 1)]
noncomputable def I_r350 : List (ℕ × ℕ) := mch I_r349 23 1
private theorem R_r350 : VR F_r350 I_r350 := vr_d (vr_root V_r349.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r351 : List (ℕ × ℕ) := F_r350 ++ [(29, 1)]
noncomputable def I_r351 : List (ℕ × ℕ) := mch I_r350 29 1
private theorem R_r351 : VR F_r351 I_r351 := vr_d R_r350 pq29 (by decide +kernel) (by decide) rfl
private def c_w188 : PLift (GW 3 F_r351 31 0 I_r351 [] = true) := ⟨by decide +kernel⟩
private lemma n184 (hP : PatsOK PATS) : Ext F_r351 31 0 3 :=
  (runV hP R_r351 c_w188.down (by decide) (by decide))

private def F_r352 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 8), (17, 1)]
private def I_r352 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r352)
private def V_r352 : PLift (RootS F_r352 F_r352 I_r352 = true) := ⟨by decide +kernel⟩
noncomputable def F_r353 : List (ℕ × ℕ) := F_r352 ++ [(23, 1)]
noncomputable def I_r353 : List (ℕ × ℕ) := mch I_r352 23 1
private theorem R_r353 : VR F_r353 I_r353 := vr_d (vr_root V_r352.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r354 : List (ℕ × ℕ) := F_r353 ++ [(29, 1)]
noncomputable def I_r354 : List (ℕ × ℕ) := mch I_r353 29 1
private theorem R_r354 : VR F_r354 I_r354 := vr_d R_r353 pq29 (by decide +kernel) (by decide) rfl
private def c_w189 : PLift (GW 3 F_r354 31 0 I_r354 [] = true) := ⟨by decide +kernel⟩
private lemma n185 (hP : PatsOK PATS) : Ext F_r354 31 0 3 :=
  (runV hP R_r354 c_w189.down (by decide) (by decide))

private def F_r355 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 9), (17, 1)]
private def I_r355 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r355)
private def V_r355 : PLift (RootS F_r355 F_r355 I_r355 = true) := ⟨by decide +kernel⟩
noncomputable def F_r356 : List (ℕ × ℕ) := F_r355 ++ [(23, 1)]
noncomputable def I_r356 : List (ℕ × ℕ) := mch I_r355 23 1
private theorem R_r356 : VR F_r356 I_r356 := vr_d (vr_root V_r355.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r357 : List (ℕ × ℕ) := F_r356 ++ [(29, 1)]
noncomputable def I_r357 : List (ℕ × ℕ) := mch I_r356 29 1
private theorem R_r357 : VR F_r357 I_r357 := vr_d R_r356 pq29 (by decide +kernel) (by decide) rfl
private def c_w190 : PLift (GW 3 F_r357 31 0 I_r357 [] = true) := ⟨by decide +kernel⟩
private lemma n186 (hP : PatsOK PATS) : Ext F_r357 31 0 3 :=
  (runV hP R_r357 c_w190.down (by decide) (by decide))

private def F_r358 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 1), (17, 1), (23, 1), (29, 1)]
private def I_r358 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r358)
private def V_r358 : PLift (RootS F_r358 F_r358 I_r358 = true) := ⟨by decide +kernel⟩
private def c_w191 : PLift (GW 3 F_r358 31 0 I_r358 [] = true) := ⟨by decide +kernel⟩
private lemma n187 (hP : PatsOK PATS) : Ext F_r358 31 0 3 :=
  (runS hP V_r358.down c_w191.down (by decide) (by decide))

private def F_r359 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 1), (17, 2), (23, 1)]
private def I_r359 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r359)
private def V_r359 : PLift (RootS F_r359 F_r359 I_r359 = true) := ⟨by decide +kernel⟩
noncomputable def F_r360 : List (ℕ × ℕ) := F_r359 ++ [(29, 1)]
noncomputable def I_r360 : List (ℕ × ℕ) := mch I_r359 29 1
private theorem R_r360 : VR F_r360 I_r360 := vr_d (vr_root V_r359.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w192 : PLift (GW 3 F_r360 31 0 I_r360 [] = true) := ⟨by decide +kernel⟩
private lemma n188 (hP : PatsOK PATS) : Ext F_r360 31 0 3 :=
  (runV hP R_r360 c_w192.down (by decide) (by decide))

private def F_r361 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 1), (17, 3), (23, 1)]
private def I_r361 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r361)
private def V_r361 : PLift (RootS F_r361 F_r361 I_r361 = true) := ⟨by decide +kernel⟩
noncomputable def F_r362 : List (ℕ × ℕ) := F_r361 ++ [(29, 1)]
noncomputable def I_r362 : List (ℕ × ℕ) := mch I_r361 29 1
private theorem R_r362 : VR F_r362 I_r362 := vr_d (vr_root V_r361.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w193 : PLift (GW 3 F_r362 31 0 I_r362 [] = true) := ⟨by decide +kernel⟩
private lemma n189 (hP : PatsOK PATS) : Ext F_r362 31 0 3 :=
  (runV hP R_r362 c_w193.down (by decide) (by decide))

private def F_r363 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 1), (17, 4)]
private def I_r363 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r363)
private def V_r363 : PLift (RootS F_r363 F_r363 I_r363 = true) := ⟨by decide +kernel⟩
noncomputable def F_r364 : List (ℕ × ℕ) := F_r363 ++ [(23, 1)]
noncomputable def I_r364 : List (ℕ × ℕ) := mch I_r363 23 1
private theorem R_r364 : VR F_r364 I_r364 := vr_d (vr_root V_r363.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r365 : List (ℕ × ℕ) := F_r364 ++ [(29, 1)]
noncomputable def I_r365 : List (ℕ × ℕ) := mch I_r364 29 1
private theorem R_r365 : VR F_r365 I_r365 := vr_d R_r364 pq29 (by decide +kernel) (by decide) rfl
private def c_w194 : PLift (GW 3 F_r365 31 0 I_r365 [] = true) := ⟨by decide +kernel⟩
private lemma n190 (hP : PatsOK PATS) : Ext F_r365 31 0 3 :=
  (runV hP R_r365 c_w194.down (by decide) (by decide))

private def F_r366 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 1), (17, 5)]
private def I_r366 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r366)
private def V_r366 : PLift (RootS F_r366 F_r366 I_r366 = true) := ⟨by decide +kernel⟩
noncomputable def F_r367 : List (ℕ × ℕ) := F_r366 ++ [(23, 1)]
noncomputable def I_r367 : List (ℕ × ℕ) := mch I_r366 23 1
private theorem R_r367 : VR F_r367 I_r367 := vr_d (vr_root V_r366.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r368 : List (ℕ × ℕ) := F_r367 ++ [(29, 1)]
noncomputable def I_r368 : List (ℕ × ℕ) := mch I_r367 29 1
private theorem R_r368 : VR F_r368 I_r368 := vr_d R_r367 pq29 (by decide +kernel) (by decide) rfl
private def c_w195 : PLift (GW 3 F_r368 31 0 I_r368 [] = true) := ⟨by decide +kernel⟩
private lemma n191 (hP : PatsOK PATS) : Ext F_r368 31 0 3 :=
  (runV hP R_r368 c_w195.down (by decide) (by decide))

private def F_r369 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 1), (17, 6)]
private def I_r369 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r369)
private def V_r369 : PLift (RootS F_r369 F_r369 I_r369 = true) := ⟨by decide +kernel⟩
noncomputable def F_r370 : List (ℕ × ℕ) := F_r369 ++ [(23, 1)]
noncomputable def I_r370 : List (ℕ × ℕ) := mch I_r369 23 1
private theorem R_r370 : VR F_r370 I_r370 := vr_d (vr_root V_r369.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r371 : List (ℕ × ℕ) := F_r370 ++ [(29, 1)]
noncomputable def I_r371 : List (ℕ × ℕ) := mch I_r370 29 1
private theorem R_r371 : VR F_r371 I_r371 := vr_d R_r370 pq29 (by decide +kernel) (by decide) rfl
private def c_w196 : PLift (GW 3 F_r371 31 0 I_r371 [] = true) := ⟨by decide +kernel⟩
private lemma n192 (hP : PatsOK PATS) : Ext F_r371 31 0 3 :=
  (runV hP R_r371 c_w196.down (by decide) (by decide))

private def F_r372 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 1), (17, 7)]
private def I_r372 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r372)
private def V_r372 : PLift (RootS F_r372 F_r372 I_r372 = true) := ⟨by decide +kernel⟩
noncomputable def F_r373 : List (ℕ × ℕ) := F_r372 ++ [(23, 1)]
noncomputable def I_r373 : List (ℕ × ℕ) := mch I_r372 23 1
private theorem R_r373 : VR F_r373 I_r373 := vr_d (vr_root V_r372.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r374 : List (ℕ × ℕ) := F_r373 ++ [(29, 1)]
noncomputable def I_r374 : List (ℕ × ℕ) := mch I_r373 29 1
private theorem R_r374 : VR F_r374 I_r374 := vr_d R_r373 pq29 (by decide +kernel) (by decide) rfl
private def c_w197 : PLift (GW 3 F_r374 31 0 I_r374 [] = true) := ⟨by decide +kernel⟩
private lemma n193 (hP : PatsOK PATS) : Ext F_r374 31 0 3 :=
  (runV hP R_r374 c_w197.down (by decide) (by decide))

private def F_r375 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 2), (17, 1), (23, 1)]
private def I_r375 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r375)
private def V_r375 : PLift (RootS F_r375 F_r375 I_r375 = true) := ⟨by decide +kernel⟩
noncomputable def F_r376 : List (ℕ × ℕ) := F_r375 ++ [(29, 1)]
noncomputable def I_r376 : List (ℕ × ℕ) := mch I_r375 29 1
private theorem R_r376 : VR F_r376 I_r376 := vr_d (vr_root V_r375.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w198 : PLift (GW 3 F_r376 31 0 I_r376 [] = true) := ⟨by decide +kernel⟩
private lemma n194 (hP : PatsOK PATS) : Ext F_r376 31 0 3 :=
  (runV hP R_r376 c_w198.down (by decide) (by decide))

private def F_r377 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 2), (17, 2), (23, 1)]
private def I_r377 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r377)
private def V_r377 : PLift (RootS F_r377 F_r377 I_r377 = true) := ⟨by decide +kernel⟩
noncomputable def F_r378 : List (ℕ × ℕ) := F_r377 ++ [(29, 1)]
noncomputable def I_r378 : List (ℕ × ℕ) := mch I_r377 29 1
private theorem R_r378 : VR F_r378 I_r378 := vr_d (vr_root V_r377.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w199 : PLift (GW 3 F_r378 31 0 I_r378 [] = true) := ⟨by decide +kernel⟩
private lemma n195 (hP : PatsOK PATS) : Ext F_r378 31 0 3 :=
  (runV hP R_r378 c_w199.down (by decide) (by decide))

private def F_r379 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 2), (17, 3)]
private def I_r379 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r379)
private def V_r379 : PLift (RootS F_r379 F_r379 I_r379 = true) := ⟨by decide +kernel⟩
noncomputable def F_r380 : List (ℕ × ℕ) := F_r379 ++ [(23, 1)]
noncomputable def I_r380 : List (ℕ × ℕ) := mch I_r379 23 1
private theorem R_r380 : VR F_r380 I_r380 := vr_d (vr_root V_r379.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r381 : List (ℕ × ℕ) := F_r380 ++ [(29, 1)]
noncomputable def I_r381 : List (ℕ × ℕ) := mch I_r380 29 1
private theorem R_r381 : VR F_r381 I_r381 := vr_d R_r380 pq29 (by decide +kernel) (by decide) rfl
private def c_w200 : PLift (GW 3 F_r381 31 0 I_r381 [] = true) := ⟨by decide +kernel⟩
private lemma n196 (hP : PatsOK PATS) : Ext F_r381 31 0 3 :=
  (runV hP R_r381 c_w200.down (by decide) (by decide))

private def F_r382 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 2), (17, 4)]
private def I_r382 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r382)
private def V_r382 : PLift (RootS F_r382 F_r382 I_r382 = true) := ⟨by decide +kernel⟩
noncomputable def F_r383 : List (ℕ × ℕ) := F_r382 ++ [(23, 1)]
noncomputable def I_r383 : List (ℕ × ℕ) := mch I_r382 23 1
private theorem R_r383 : VR F_r383 I_r383 := vr_d (vr_root V_r382.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r384 : List (ℕ × ℕ) := F_r383 ++ [(29, 1)]
noncomputable def I_r384 : List (ℕ × ℕ) := mch I_r383 29 1
private theorem R_r384 : VR F_r384 I_r384 := vr_d R_r383 pq29 (by decide +kernel) (by decide) rfl
private def c_w201 : PLift (GW 3 F_r384 31 0 I_r384 [] = true) := ⟨by decide +kernel⟩
private lemma n197 (hP : PatsOK PATS) : Ext F_r384 31 0 3 :=
  (runV hP R_r384 c_w201.down (by decide) (by decide))

private def F_r385 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 2), (17, 5)]
private def I_r385 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r385)
private def V_r385 : PLift (RootS F_r385 F_r385 I_r385 = true) := ⟨by decide +kernel⟩
noncomputable def F_r386 : List (ℕ × ℕ) := F_r385 ++ [(23, 1)]
noncomputable def I_r386 : List (ℕ × ℕ) := mch I_r385 23 1
private theorem R_r386 : VR F_r386 I_r386 := vr_d (vr_root V_r385.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r387 : List (ℕ × ℕ) := F_r386 ++ [(29, 1)]
noncomputable def I_r387 : List (ℕ × ℕ) := mch I_r386 29 1
private theorem R_r387 : VR F_r387 I_r387 := vr_d R_r386 pq29 (by decide +kernel) (by decide) rfl
private def c_w202 : PLift (GW 3 F_r387 31 0 I_r387 [] = true) := ⟨by decide +kernel⟩
private lemma n198 (hP : PatsOK PATS) : Ext F_r387 31 0 3 :=
  (runV hP R_r387 c_w202.down (by decide) (by decide))

private def F_r388 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 2)]
private def I_r388 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r388)
private def V_r388 : PLift (RootS F_r388 F_r388 I_r388 = true) := ⟨by decide +kernel⟩
noncomputable def F_r389 : List (ℕ × ℕ) := F_r388 ++ [(17, 6)]
noncomputable def I_r389 : List (ℕ × ℕ) := mch I_r388 17 6
private theorem R_r389 : VR F_r389 I_r389 := vr_d (vr_root V_r388.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r390 : List (ℕ × ℕ) := F_r389 ++ [(23, 1)]
noncomputable def I_r390 : List (ℕ × ℕ) := mch I_r389 23 1
private theorem R_r390 : VR F_r390 I_r390 := vr_d R_r389 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r391 : List (ℕ × ℕ) := F_r390 ++ [(29, 1)]
noncomputable def I_r391 : List (ℕ × ℕ) := mch I_r390 29 1
private theorem R_r391 : VR F_r391 I_r391 := vr_d R_r390 pq29 (by decide +kernel) (by decide) rfl
private def c_w203 : PLift (GW 3 F_r391 31 0 I_r391 [] = true) := ⟨by decide +kernel⟩
private lemma n199 (hP : PatsOK PATS) : Ext F_r391 31 0 3 :=
  (runV hP R_r391 c_w203.down (by decide) (by decide))

private def F_r392 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 3), (17, 1), (23, 1)]
private def I_r392 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r392)
private def V_r392 : PLift (RootS F_r392 F_r392 I_r392 = true) := ⟨by decide +kernel⟩
noncomputable def F_r393 : List (ℕ × ℕ) := F_r392 ++ [(29, 1)]
noncomputable def I_r393 : List (ℕ × ℕ) := mch I_r392 29 1
private theorem R_r393 : VR F_r393 I_r393 := vr_d (vr_root V_r392.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w204 : PLift (GW 3 F_r393 31 0 I_r393 [] = true) := ⟨by decide +kernel⟩
private lemma n200 (hP : PatsOK PATS) : Ext F_r393 31 0 3 :=
  (runV hP R_r393 c_w204.down (by decide) (by decide))

private def F_r394 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 3), (17, 2)]
private def I_r394 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r394)
private def V_r394 : PLift (RootS F_r394 F_r394 I_r394 = true) := ⟨by decide +kernel⟩
noncomputable def F_r395 : List (ℕ × ℕ) := F_r394 ++ [(23, 1)]
noncomputable def I_r395 : List (ℕ × ℕ) := mch I_r394 23 1
private theorem R_r395 : VR F_r395 I_r395 := vr_d (vr_root V_r394.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r396 : List (ℕ × ℕ) := F_r395 ++ [(29, 1)]
noncomputable def I_r396 : List (ℕ × ℕ) := mch I_r395 29 1
private theorem R_r396 : VR F_r396 I_r396 := vr_d R_r395 pq29 (by decide +kernel) (by decide) rfl
private def c_w205 : PLift (GW 3 F_r396 31 0 I_r396 [] = true) := ⟨by decide +kernel⟩
private lemma n201 (hP : PatsOK PATS) : Ext F_r396 31 0 3 :=
  (runV hP R_r396 c_w205.down (by decide) (by decide))

private def F_r397 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 3), (17, 3)]
private def I_r397 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r397)
private def V_r397 : PLift (RootS F_r397 F_r397 I_r397 = true) := ⟨by decide +kernel⟩
noncomputable def F_r398 : List (ℕ × ℕ) := F_r397 ++ [(23, 1)]
noncomputable def I_r398 : List (ℕ × ℕ) := mch I_r397 23 1
private theorem R_r398 : VR F_r398 I_r398 := vr_d (vr_root V_r397.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r399 : List (ℕ × ℕ) := F_r398 ++ [(29, 1)]
noncomputable def I_r399 : List (ℕ × ℕ) := mch I_r398 29 1
private theorem R_r399 : VR F_r399 I_r399 := vr_d R_r398 pq29 (by decide +kernel) (by decide) rfl
private def c_w206 : PLift (GW 3 F_r399 31 0 I_r399 [] = true) := ⟨by decide +kernel⟩
private lemma n202 (hP : PatsOK PATS) : Ext F_r399 31 0 3 :=
  (runV hP R_r399 c_w206.down (by decide) (by decide))

private def F_r400 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 3)]
private def I_r400 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r400)
private def V_r400 : PLift (RootS F_r400 F_r400 I_r400 = true) := ⟨by decide +kernel⟩
noncomputable def F_r401 : List (ℕ × ℕ) := F_r400 ++ [(17, 4)]
noncomputable def I_r401 : List (ℕ × ℕ) := mch I_r400 17 4
private theorem R_r401 : VR F_r401 I_r401 := vr_d (vr_root V_r400.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r402 : List (ℕ × ℕ) := F_r401 ++ [(23, 1)]
noncomputable def I_r402 : List (ℕ × ℕ) := mch I_r401 23 1
private theorem R_r402 : VR F_r402 I_r402 := vr_d R_r401 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r403 : List (ℕ × ℕ) := F_r402 ++ [(29, 1)]
noncomputable def I_r403 : List (ℕ × ℕ) := mch I_r402 29 1
private theorem R_r403 : VR F_r403 I_r403 := vr_d R_r402 pq29 (by decide +kernel) (by decide) rfl
private def c_w207 : PLift (GW 3 F_r403 31 0 I_r403 [] = true) := ⟨by decide +kernel⟩
private lemma n203 (hP : PatsOK PATS) : Ext F_r403 31 0 3 :=
  (runV hP R_r403 c_w207.down (by decide) (by decide))

noncomputable def F_r404 : List (ℕ × ℕ) := F_r400 ++ [(17, 5)]
noncomputable def I_r404 : List (ℕ × ℕ) := mch I_r400 17 5
private theorem R_r404 : VR F_r404 I_r404 := vr_d (vr_root V_r400.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r405 : List (ℕ × ℕ) := F_r404 ++ [(23, 1)]
noncomputable def I_r405 : List (ℕ × ℕ) := mch I_r404 23 1
private theorem R_r405 : VR F_r405 I_r405 := vr_d R_r404 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r406 : List (ℕ × ℕ) := F_r405 ++ [(29, 1)]
noncomputable def I_r406 : List (ℕ × ℕ) := mch I_r405 29 1
private theorem R_r406 : VR F_r406 I_r406 := vr_d R_r405 pq29 (by decide +kernel) (by decide) rfl
private def c_w208 : PLift (GW 3 F_r406 31 0 I_r406 [] = true) := ⟨by decide +kernel⟩
private lemma n204 (hP : PatsOK PATS) : Ext F_r406 31 0 3 :=
  (runV hP R_r406 c_w208.down (by decide) (by decide))

private def F_r407 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 4), (17, 1)]
private def I_r407 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r407)
private def V_r407 : PLift (RootS F_r407 F_r407 I_r407 = true) := ⟨by decide +kernel⟩
noncomputable def F_r408 : List (ℕ × ℕ) := F_r407 ++ [(23, 1)]
noncomputable def I_r408 : List (ℕ × ℕ) := mch I_r407 23 1
private theorem R_r408 : VR F_r408 I_r408 := vr_d (vr_root V_r407.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r409 : List (ℕ × ℕ) := F_r408 ++ [(29, 1)]
noncomputable def I_r409 : List (ℕ × ℕ) := mch I_r408 29 1
private theorem R_r409 : VR F_r409 I_r409 := vr_d R_r408 pq29 (by decide +kernel) (by decide) rfl
private def c_w209 : PLift (GW 3 F_r409 31 0 I_r409 [] = true) := ⟨by decide +kernel⟩
private lemma n205 (hP : PatsOK PATS) : Ext F_r409 31 0 3 :=
  (runV hP R_r409 c_w209.down (by decide) (by decide))

private def F_r410 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 4), (17, 2)]
private def I_r410 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r410)
private def V_r410 : PLift (RootS F_r410 F_r410 I_r410 = true) := ⟨by decide +kernel⟩
noncomputable def F_r411 : List (ℕ × ℕ) := F_r410 ++ [(23, 1)]
noncomputable def I_r411 : List (ℕ × ℕ) := mch I_r410 23 1
private theorem R_r411 : VR F_r411 I_r411 := vr_d (vr_root V_r410.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r412 : List (ℕ × ℕ) := F_r411 ++ [(29, 1)]
noncomputable def I_r412 : List (ℕ × ℕ) := mch I_r411 29 1
private theorem R_r412 : VR F_r412 I_r412 := vr_d R_r411 pq29 (by decide +kernel) (by decide) rfl
private def c_w210 : PLift (GW 3 F_r412 31 0 I_r412 [] = true) := ⟨by decide +kernel⟩
private lemma n206 (hP : PatsOK PATS) : Ext F_r412 31 0 3 :=
  (runV hP R_r412 c_w210.down (by decide) (by decide))

private def F_r413 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 4)]
private def I_r413 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r413)
private def V_r413 : PLift (RootS F_r413 F_r413 I_r413 = true) := ⟨by decide +kernel⟩
noncomputable def F_r414 : List (ℕ × ℕ) := F_r413 ++ [(17, 3)]
noncomputable def I_r414 : List (ℕ × ℕ) := mch I_r413 17 3
private theorem R_r414 : VR F_r414 I_r414 := vr_d (vr_root V_r413.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r415 : List (ℕ × ℕ) := F_r414 ++ [(23, 1)]
noncomputable def I_r415 : List (ℕ × ℕ) := mch I_r414 23 1
private theorem R_r415 : VR F_r415 I_r415 := vr_d R_r414 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r416 : List (ℕ × ℕ) := F_r415 ++ [(29, 1)]
noncomputable def I_r416 : List (ℕ × ℕ) := mch I_r415 29 1
private theorem R_r416 : VR F_r416 I_r416 := vr_d R_r415 pq29 (by decide +kernel) (by decide) rfl
private def c_w211 : PLift (GW 3 F_r416 31 0 I_r416 [] = true) := ⟨by decide +kernel⟩
private lemma n207 (hP : PatsOK PATS) : Ext F_r416 31 0 3 :=
  (runV hP R_r416 c_w211.down (by decide) (by decide))

noncomputable def F_r417 : List (ℕ × ℕ) := F_r413 ++ [(17, 4)]
noncomputable def I_r417 : List (ℕ × ℕ) := mch I_r413 17 4
private theorem R_r417 : VR F_r417 I_r417 := vr_d (vr_root V_r413.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r418 : List (ℕ × ℕ) := F_r417 ++ [(23, 1)]
noncomputable def I_r418 : List (ℕ × ℕ) := mch I_r417 23 1
private theorem R_r418 : VR F_r418 I_r418 := vr_d R_r417 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r419 : List (ℕ × ℕ) := F_r418 ++ [(29, 1)]
noncomputable def I_r419 : List (ℕ × ℕ) := mch I_r418 29 1
private theorem R_r419 : VR F_r419 I_r419 := vr_d R_r418 pq29 (by decide +kernel) (by decide) rfl
private def c_w212 : PLift (GW 3 F_r419 31 0 I_r419 [] = true) := ⟨by decide +kernel⟩
private lemma n208 (hP : PatsOK PATS) : Ext F_r419 31 0 3 :=
  (runV hP R_r419 c_w212.down (by decide) (by decide))

private def F_r420 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 5), (17, 1)]
private def I_r420 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r420)
private def V_r420 : PLift (RootS F_r420 F_r420 I_r420 = true) := ⟨by decide +kernel⟩
noncomputable def F_r421 : List (ℕ × ℕ) := F_r420 ++ [(23, 1)]
noncomputable def I_r421 : List (ℕ × ℕ) := mch I_r420 23 1
private theorem R_r421 : VR F_r421 I_r421 := vr_d (vr_root V_r420.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r422 : List (ℕ × ℕ) := F_r421 ++ [(29, 1)]
noncomputable def I_r422 : List (ℕ × ℕ) := mch I_r421 29 1
private theorem R_r422 : VR F_r422 I_r422 := vr_d R_r421 pq29 (by decide +kernel) (by decide) rfl
private def c_w213 : PLift (GW 3 F_r422 31 0 I_r422 [] = true) := ⟨by decide +kernel⟩
private lemma n209 (hP : PatsOK PATS) : Ext F_r422 31 0 3 :=
  (runV hP R_r422 c_w213.down (by decide) (by decide))

private def F_r423 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 5), (17, 2)]
private def I_r423 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r423)
private def V_r423 : PLift (RootS F_r423 F_r423 I_r423 = true) := ⟨by decide +kernel⟩
noncomputable def F_r424 : List (ℕ × ℕ) := F_r423 ++ [(23, 1)]
noncomputable def I_r424 : List (ℕ × ℕ) := mch I_r423 23 1
private theorem R_r424 : VR F_r424 I_r424 := vr_d (vr_root V_r423.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r425 : List (ℕ × ℕ) := F_r424 ++ [(29, 1)]
noncomputable def I_r425 : List (ℕ × ℕ) := mch I_r424 29 1
private theorem R_r425 : VR F_r425 I_r425 := vr_d R_r424 pq29 (by decide +kernel) (by decide) rfl
private def c_w214 : PLift (GW 3 F_r425 31 0 I_r425 [] = true) := ⟨by decide +kernel⟩
private lemma n210 (hP : PatsOK PATS) : Ext F_r425 31 0 3 :=
  (runV hP R_r425 c_w214.down (by decide) (by decide))

private def F_r426 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 5)]
private def I_r426 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r426)
private def V_r426 : PLift (RootS F_r426 F_r426 I_r426 = true) := ⟨by decide +kernel⟩
noncomputable def F_r427 : List (ℕ × ℕ) := F_r426 ++ [(17, 3)]
noncomputable def I_r427 : List (ℕ × ℕ) := mch I_r426 17 3
private theorem R_r427 : VR F_r427 I_r427 := vr_d (vr_root V_r426.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r428 : List (ℕ × ℕ) := F_r427 ++ [(23, 1)]
noncomputable def I_r428 : List (ℕ × ℕ) := mch I_r427 23 1
private theorem R_r428 : VR F_r428 I_r428 := vr_d R_r427 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r429 : List (ℕ × ℕ) := F_r428 ++ [(29, 1)]
noncomputable def I_r429 : List (ℕ × ℕ) := mch I_r428 29 1
private theorem R_r429 : VR F_r429 I_r429 := vr_d R_r428 pq29 (by decide +kernel) (by decide) rfl
private def c_w215 : PLift (GW 3 F_r429 31 0 I_r429 [] = true) := ⟨by decide +kernel⟩
private lemma n211 (hP : PatsOK PATS) : Ext F_r429 31 0 3 :=
  (runV hP R_r429 c_w215.down (by decide) (by decide))

private def F_r430 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 6), (17, 1)]
private def I_r430 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r430)
private def V_r430 : PLift (RootS F_r430 F_r430 I_r430 = true) := ⟨by decide +kernel⟩
noncomputable def F_r431 : List (ℕ × ℕ) := F_r430 ++ [(23, 1)]
noncomputable def I_r431 : List (ℕ × ℕ) := mch I_r430 23 1
private theorem R_r431 : VR F_r431 I_r431 := vr_d (vr_root V_r430.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r432 : List (ℕ × ℕ) := F_r431 ++ [(29, 1)]
noncomputable def I_r432 : List (ℕ × ℕ) := mch I_r431 29 1
private theorem R_r432 : VR F_r432 I_r432 := vr_d R_r431 pq29 (by decide +kernel) (by decide) rfl
private def c_w216 : PLift (GW 3 F_r432 31 0 I_r432 [] = true) := ⟨by decide +kernel⟩
private lemma n212 (hP : PatsOK PATS) : Ext F_r432 31 0 3 :=
  (runV hP R_r432 c_w216.down (by decide) (by decide))

private def F_r433 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 6)]
private def I_r433 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r433)
private def V_r433 : PLift (RootS F_r433 F_r433 I_r433 = true) := ⟨by decide +kernel⟩
noncomputable def F_r434 : List (ℕ × ℕ) := F_r433 ++ [(17, 2)]
noncomputable def I_r434 : List (ℕ × ℕ) := mch I_r433 17 2
private theorem R_r434 : VR F_r434 I_r434 := vr_d (vr_root V_r433.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r435 : List (ℕ × ℕ) := F_r434 ++ [(23, 1)]
noncomputable def I_r435 : List (ℕ × ℕ) := mch I_r434 23 1
private theorem R_r435 : VR F_r435 I_r435 := vr_d R_r434 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r436 : List (ℕ × ℕ) := F_r435 ++ [(29, 1)]
noncomputable def I_r436 : List (ℕ × ℕ) := mch I_r435 29 1
private theorem R_r436 : VR F_r436 I_r436 := vr_d R_r435 pq29 (by decide +kernel) (by decide) rfl
private def c_w217 : PLift (GW 3 F_r436 31 0 I_r436 [] = true) := ⟨by decide +kernel⟩
private lemma n213 (hP : PatsOK PATS) : Ext F_r436 31 0 3 :=
  (runV hP R_r436 c_w217.down (by decide) (by decide))

private def F_r437 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 7), (17, 1)]
private def I_r437 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r437)
private def V_r437 : PLift (RootS F_r437 F_r437 I_r437 = true) := ⟨by decide +kernel⟩
noncomputable def F_r438 : List (ℕ × ℕ) := F_r437 ++ [(23, 1)]
noncomputable def I_r438 : List (ℕ × ℕ) := mch I_r437 23 1
private theorem R_r438 : VR F_r438 I_r438 := vr_d (vr_root V_r437.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r439 : List (ℕ × ℕ) := F_r438 ++ [(29, 1)]
noncomputable def I_r439 : List (ℕ × ℕ) := mch I_r438 29 1
private theorem R_r439 : VR F_r439 I_r439 := vr_d R_r438 pq29 (by decide +kernel) (by decide) rfl
private def c_w218 : PLift (GW 3 F_r439 31 0 I_r439 [] = true) := ⟨by decide +kernel⟩
private lemma n214 (hP : PatsOK PATS) : Ext F_r439 31 0 3 :=
  (runV hP R_r439 c_w218.down (by decide) (by decide))

private def F_r440 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 7)]
private def I_r440 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r440)
private def V_r440 : PLift (RootS F_r440 F_r440 I_r440 = true) := ⟨by decide +kernel⟩
noncomputable def F_r441 : List (ℕ × ℕ) := F_r440 ++ [(17, 2)]
noncomputable def I_r441 : List (ℕ × ℕ) := mch I_r440 17 2
private theorem R_r441 : VR F_r441 I_r441 := vr_d (vr_root V_r440.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r442 : List (ℕ × ℕ) := F_r441 ++ [(23, 1)]
noncomputable def I_r442 : List (ℕ × ℕ) := mch I_r441 23 1
private theorem R_r442 : VR F_r442 I_r442 := vr_d R_r441 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r443 : List (ℕ × ℕ) := F_r442 ++ [(29, 1)]
noncomputable def I_r443 : List (ℕ × ℕ) := mch I_r442 29 1
private theorem R_r443 : VR F_r443 I_r443 := vr_d R_r442 pq29 (by decide +kernel) (by decide) rfl
private def c_w219 : PLift (GW 3 F_r443 31 0 I_r443 [] = true) := ⟨by decide +kernel⟩
private lemma n215 (hP : PatsOK PATS) : Ext F_r443 31 0 3 :=
  (runV hP R_r443 c_w219.down (by decide) (by decide))

private def F_r444 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 8), (17, 1)]
private def I_r444 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r444)
private def V_r444 : PLift (RootS F_r444 F_r444 I_r444 = true) := ⟨by decide +kernel⟩
noncomputable def F_r445 : List (ℕ × ℕ) := F_r444 ++ [(23, 1)]
noncomputable def I_r445 : List (ℕ × ℕ) := mch I_r444 23 1
private theorem R_r445 : VR F_r445 I_r445 := vr_d (vr_root V_r444.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r446 : List (ℕ × ℕ) := F_r445 ++ [(29, 1)]
noncomputable def I_r446 : List (ℕ × ℕ) := mch I_r445 29 1
private theorem R_r446 : VR F_r446 I_r446 := vr_d R_r445 pq29 (by decide +kernel) (by decide) rfl
private def c_w220 : PLift (GW 3 F_r446 31 0 I_r446 [] = true) := ⟨by decide +kernel⟩
private lemma n216 (hP : PatsOK PATS) : Ext F_r446 31 0 3 :=
  (runV hP R_r446 c_w220.down (by decide) (by decide))

private def F_r447 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 1), (17, 1), (23, 1), (29, 1)]
private def I_r447 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r447)
private def V_r447 : PLift (RootS F_r447 F_r447 I_r447 = true) := ⟨by decide +kernel⟩
private def c_w221 : PLift (GW 3 F_r447 31 0 I_r447 [] = true) := ⟨by decide +kernel⟩
private lemma n217 (hP : PatsOK PATS) : Ext F_r447 31 0 3 :=
  (runS hP V_r447.down c_w221.down (by decide) (by decide))

private def F_r448 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 1), (17, 2), (23, 1)]
private def I_r448 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r448)
private def V_r448 : PLift (RootS F_r448 F_r448 I_r448 = true) := ⟨by decide +kernel⟩
noncomputable def F_r449 : List (ℕ × ℕ) := F_r448 ++ [(29, 1)]
noncomputable def I_r449 : List (ℕ × ℕ) := mch I_r448 29 1
private theorem R_r449 : VR F_r449 I_r449 := vr_d (vr_root V_r448.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w222 : PLift (GW 3 F_r449 31 0 I_r449 [] = true) := ⟨by decide +kernel⟩
private lemma n218 (hP : PatsOK PATS) : Ext F_r449 31 0 3 :=
  (runV hP R_r449 c_w222.down (by decide) (by decide))

private def F_r450 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 1), (17, 3), (23, 1)]
private def I_r450 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r450)
private def V_r450 : PLift (RootS F_r450 F_r450 I_r450 = true) := ⟨by decide +kernel⟩
noncomputable def F_r451 : List (ℕ × ℕ) := F_r450 ++ [(29, 1)]
noncomputable def I_r451 : List (ℕ × ℕ) := mch I_r450 29 1
private theorem R_r451 : VR F_r451 I_r451 := vr_d (vr_root V_r450.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w223 : PLift (GW 3 F_r451 31 0 I_r451 [] = true) := ⟨by decide +kernel⟩
private lemma n219 (hP : PatsOK PATS) : Ext F_r451 31 0 3 :=
  (runV hP R_r451 c_w223.down (by decide) (by decide))

private def F_r452 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 1), (17, 4)]
private def I_r452 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r452)
private def V_r452 : PLift (RootS F_r452 F_r452 I_r452 = true) := ⟨by decide +kernel⟩
noncomputable def F_r453 : List (ℕ × ℕ) := F_r452 ++ [(23, 1)]
noncomputable def I_r453 : List (ℕ × ℕ) := mch I_r452 23 1
private theorem R_r453 : VR F_r453 I_r453 := vr_d (vr_root V_r452.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r454 : List (ℕ × ℕ) := F_r453 ++ [(29, 1)]
noncomputable def I_r454 : List (ℕ × ℕ) := mch I_r453 29 1
private theorem R_r454 : VR F_r454 I_r454 := vr_d R_r453 pq29 (by decide +kernel) (by decide) rfl
private def c_w224 : PLift (GW 3 F_r454 31 0 I_r454 [] = true) := ⟨by decide +kernel⟩
private lemma n220 (hP : PatsOK PATS) : Ext F_r454 31 0 3 :=
  (runV hP R_r454 c_w224.down (by decide) (by decide))

private def F_r455 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 1), (17, 5)]
private def I_r455 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r455)
private def V_r455 : PLift (RootS F_r455 F_r455 I_r455 = true) := ⟨by decide +kernel⟩
noncomputable def F_r456 : List (ℕ × ℕ) := F_r455 ++ [(23, 1)]
noncomputable def I_r456 : List (ℕ × ℕ) := mch I_r455 23 1
private theorem R_r456 : VR F_r456 I_r456 := vr_d (vr_root V_r455.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r457 : List (ℕ × ℕ) := F_r456 ++ [(29, 1)]
noncomputable def I_r457 : List (ℕ × ℕ) := mch I_r456 29 1
private theorem R_r457 : VR F_r457 I_r457 := vr_d R_r456 pq29 (by decide +kernel) (by decide) rfl
private def c_w225 : PLift (GW 3 F_r457 31 0 I_r457 [] = true) := ⟨by decide +kernel⟩
private lemma n221 (hP : PatsOK PATS) : Ext F_r457 31 0 3 :=
  (runV hP R_r457 c_w225.down (by decide) (by decide))

private def F_r458 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 1), (17, 6)]
private def I_r458 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r458)
private def V_r458 : PLift (RootS F_r458 F_r458 I_r458 = true) := ⟨by decide +kernel⟩
noncomputable def F_r459 : List (ℕ × ℕ) := F_r458 ++ [(23, 1)]
noncomputable def I_r459 : List (ℕ × ℕ) := mch I_r458 23 1
private theorem R_r459 : VR F_r459 I_r459 := vr_d (vr_root V_r458.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r460 : List (ℕ × ℕ) := F_r459 ++ [(29, 1)]
noncomputable def I_r460 : List (ℕ × ℕ) := mch I_r459 29 1
private theorem R_r460 : VR F_r460 I_r460 := vr_d R_r459 pq29 (by decide +kernel) (by decide) rfl
private def c_w226 : PLift (GW 3 F_r460 31 0 I_r460 [] = true) := ⟨by decide +kernel⟩
private lemma n222 (hP : PatsOK PATS) : Ext F_r460 31 0 3 :=
  (runV hP R_r460 c_w226.down (by decide) (by decide))

private def F_r461 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 2), (17, 1), (23, 1)]
private def I_r461 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r461)
private def V_r461 : PLift (RootS F_r461 F_r461 I_r461 = true) := ⟨by decide +kernel⟩
noncomputable def F_r462 : List (ℕ × ℕ) := F_r461 ++ [(29, 1)]
noncomputable def I_r462 : List (ℕ × ℕ) := mch I_r461 29 1
private theorem R_r462 : VR F_r462 I_r462 := vr_d (vr_root V_r461.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w227 : PLift (GW 3 F_r462 31 0 I_r462 [] = true) := ⟨by decide +kernel⟩
private lemma n223 (hP : PatsOK PATS) : Ext F_r462 31 0 3 :=
  (runV hP R_r462 c_w227.down (by decide) (by decide))

private def F_r463 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 2), (17, 2)]
private def I_r463 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r463)
private def V_r463 : PLift (RootS F_r463 F_r463 I_r463 = true) := ⟨by decide +kernel⟩
noncomputable def F_r464 : List (ℕ × ℕ) := F_r463 ++ [(23, 1)]
noncomputable def I_r464 : List (ℕ × ℕ) := mch I_r463 23 1
private theorem R_r464 : VR F_r464 I_r464 := vr_d (vr_root V_r463.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r465 : List (ℕ × ℕ) := F_r464 ++ [(29, 1)]
noncomputable def I_r465 : List (ℕ × ℕ) := mch I_r464 29 1
private theorem R_r465 : VR F_r465 I_r465 := vr_d R_r464 pq29 (by decide +kernel) (by decide) rfl
private def c_w228 : PLift (GW 3 F_r465 31 0 I_r465 [] = true) := ⟨by decide +kernel⟩
private lemma n224 (hP : PatsOK PATS) : Ext F_r465 31 0 3 :=
  (runV hP R_r465 c_w228.down (by decide) (by decide))

private def F_r466 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 2), (17, 3)]
private def I_r466 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r466)
private def V_r466 : PLift (RootS F_r466 F_r466 I_r466 = true) := ⟨by decide +kernel⟩
noncomputable def F_r467 : List (ℕ × ℕ) := F_r466 ++ [(23, 1)]
noncomputable def I_r467 : List (ℕ × ℕ) := mch I_r466 23 1
private theorem R_r467 : VR F_r467 I_r467 := vr_d (vr_root V_r466.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r468 : List (ℕ × ℕ) := F_r467 ++ [(29, 1)]
noncomputable def I_r468 : List (ℕ × ℕ) := mch I_r467 29 1
private theorem R_r468 : VR F_r468 I_r468 := vr_d R_r467 pq29 (by decide +kernel) (by decide) rfl
private def c_w229 : PLift (GW 3 F_r468 31 0 I_r468 [] = true) := ⟨by decide +kernel⟩
private lemma n225 (hP : PatsOK PATS) : Ext F_r468 31 0 3 :=
  (runV hP R_r468 c_w229.down (by decide) (by decide))

private def F_r469 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 2), (17, 4)]
private def I_r469 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r469)
private def V_r469 : PLift (RootS F_r469 F_r469 I_r469 = true) := ⟨by decide +kernel⟩
noncomputable def F_r470 : List (ℕ × ℕ) := F_r469 ++ [(23, 1)]
noncomputable def I_r470 : List (ℕ × ℕ) := mch I_r469 23 1
private theorem R_r470 : VR F_r470 I_r470 := vr_d (vr_root V_r469.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r471 : List (ℕ × ℕ) := F_r470 ++ [(29, 1)]
noncomputable def I_r471 : List (ℕ × ℕ) := mch I_r470 29 1
private theorem R_r471 : VR F_r471 I_r471 := vr_d R_r470 pq29 (by decide +kernel) (by decide) rfl
private def c_w230 : PLift (GW 3 F_r471 31 0 I_r471 [] = true) := ⟨by decide +kernel⟩
private lemma n226 (hP : PatsOK PATS) : Ext F_r471 31 0 3 :=
  (runV hP R_r471 c_w230.down (by decide) (by decide))

private def F_r472 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 2)]
private def I_r472 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r472)
private def V_r472 : PLift (RootS F_r472 F_r472 I_r472 = true) := ⟨by decide +kernel⟩
noncomputable def F_r473 : List (ℕ × ℕ) := F_r472 ++ [(17, 5)]
noncomputable def I_r473 : List (ℕ × ℕ) := mch I_r472 17 5
private theorem R_r473 : VR F_r473 I_r473 := vr_d (vr_root V_r472.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r474 : List (ℕ × ℕ) := F_r473 ++ [(23, 1)]
noncomputable def I_r474 : List (ℕ × ℕ) := mch I_r473 23 1
private theorem R_r474 : VR F_r474 I_r474 := vr_d R_r473 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r475 : List (ℕ × ℕ) := F_r474 ++ [(29, 1)]
noncomputable def I_r475 : List (ℕ × ℕ) := mch I_r474 29 1
private theorem R_r475 : VR F_r475 I_r475 := vr_d R_r474 pq29 (by decide +kernel) (by decide) rfl
private def c_w231 : PLift (GW 3 F_r475 31 0 I_r475 [] = true) := ⟨by decide +kernel⟩
private lemma n227 (hP : PatsOK PATS) : Ext F_r475 31 0 3 :=
  (runV hP R_r475 c_w231.down (by decide) (by decide))

private def F_r476 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 3), (17, 1), (23, 1)]
private def I_r476 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r476)
private def V_r476 : PLift (RootS F_r476 F_r476 I_r476 = true) := ⟨by decide +kernel⟩
noncomputable def F_r477 : List (ℕ × ℕ) := F_r476 ++ [(29, 1)]
noncomputable def I_r477 : List (ℕ × ℕ) := mch I_r476 29 1
private theorem R_r477 : VR F_r477 I_r477 := vr_d (vr_root V_r476.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w232 : PLift (GW 3 F_r477 31 0 I_r477 [] = true) := ⟨by decide +kernel⟩
private lemma n228 (hP : PatsOK PATS) : Ext F_r477 31 0 3 :=
  (runV hP R_r477 c_w232.down (by decide) (by decide))

private def F_r478 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 3), (17, 2)]
private def I_r478 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r478)
private def V_r478 : PLift (RootS F_r478 F_r478 I_r478 = true) := ⟨by decide +kernel⟩
noncomputable def F_r479 : List (ℕ × ℕ) := F_r478 ++ [(23, 1)]
noncomputable def I_r479 : List (ℕ × ℕ) := mch I_r478 23 1
private theorem R_r479 : VR F_r479 I_r479 := vr_d (vr_root V_r478.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r480 : List (ℕ × ℕ) := F_r479 ++ [(29, 1)]
noncomputable def I_r480 : List (ℕ × ℕ) := mch I_r479 29 1
private theorem R_r480 : VR F_r480 I_r480 := vr_d R_r479 pq29 (by decide +kernel) (by decide) rfl
private def c_w233 : PLift (GW 3 F_r480 31 0 I_r480 [] = true) := ⟨by decide +kernel⟩
private lemma n229 (hP : PatsOK PATS) : Ext F_r480 31 0 3 :=
  (runV hP R_r480 c_w233.down (by decide) (by decide))

private def F_r481 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 3), (17, 3)]
private def I_r481 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r481)
private def V_r481 : PLift (RootS F_r481 F_r481 I_r481 = true) := ⟨by decide +kernel⟩
noncomputable def F_r482 : List (ℕ × ℕ) := F_r481 ++ [(23, 1)]
noncomputable def I_r482 : List (ℕ × ℕ) := mch I_r481 23 1
private theorem R_r482 : VR F_r482 I_r482 := vr_d (vr_root V_r481.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r483 : List (ℕ × ℕ) := F_r482 ++ [(29, 1)]
noncomputable def I_r483 : List (ℕ × ℕ) := mch I_r482 29 1
private theorem R_r483 : VR F_r483 I_r483 := vr_d R_r482 pq29 (by decide +kernel) (by decide) rfl
private def c_w234 : PLift (GW 3 F_r483 31 0 I_r483 [] = true) := ⟨by decide +kernel⟩
private lemma n230 (hP : PatsOK PATS) : Ext F_r483 31 0 3 :=
  (runV hP R_r483 c_w234.down (by decide) (by decide))

private def F_r484 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 3)]
private def I_r484 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r484)
private def V_r484 : PLift (RootS F_r484 F_r484 I_r484 = true) := ⟨by decide +kernel⟩
noncomputable def F_r485 : List (ℕ × ℕ) := F_r484 ++ [(17, 4)]
noncomputable def I_r485 : List (ℕ × ℕ) := mch I_r484 17 4
private theorem R_r485 : VR F_r485 I_r485 := vr_d (vr_root V_r484.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r486 : List (ℕ × ℕ) := F_r485 ++ [(23, 1)]
noncomputable def I_r486 : List (ℕ × ℕ) := mch I_r485 23 1
private theorem R_r486 : VR F_r486 I_r486 := vr_d R_r485 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r487 : List (ℕ × ℕ) := F_r486 ++ [(29, 1)]
noncomputable def I_r487 : List (ℕ × ℕ) := mch I_r486 29 1
private theorem R_r487 : VR F_r487 I_r487 := vr_d R_r486 pq29 (by decide +kernel) (by decide) rfl
private def c_w235 : PLift (GW 3 F_r487 31 0 I_r487 [] = true) := ⟨by decide +kernel⟩
private lemma n231 (hP : PatsOK PATS) : Ext F_r487 31 0 3 :=
  (runV hP R_r487 c_w235.down (by decide) (by decide))

private def F_r488 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 4), (17, 1)]
private def I_r488 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r488)
private def V_r488 : PLift (RootS F_r488 F_r488 I_r488 = true) := ⟨by decide +kernel⟩
noncomputable def F_r489 : List (ℕ × ℕ) := F_r488 ++ [(23, 1)]
noncomputable def I_r489 : List (ℕ × ℕ) := mch I_r488 23 1
private theorem R_r489 : VR F_r489 I_r489 := vr_d (vr_root V_r488.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r490 : List (ℕ × ℕ) := F_r489 ++ [(29, 1)]
noncomputable def I_r490 : List (ℕ × ℕ) := mch I_r489 29 1
private theorem R_r490 : VR F_r490 I_r490 := vr_d R_r489 pq29 (by decide +kernel) (by decide) rfl
private def c_w236 : PLift (GW 3 F_r490 31 0 I_r490 [] = true) := ⟨by decide +kernel⟩
private lemma n232 (hP : PatsOK PATS) : Ext F_r490 31 0 3 :=
  (runV hP R_r490 c_w236.down (by decide) (by decide))

private def F_r491 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 4), (17, 2)]
private def I_r491 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r491)
private def V_r491 : PLift (RootS F_r491 F_r491 I_r491 = true) := ⟨by decide +kernel⟩
noncomputable def F_r492 : List (ℕ × ℕ) := F_r491 ++ [(23, 1)]
noncomputable def I_r492 : List (ℕ × ℕ) := mch I_r491 23 1
private theorem R_r492 : VR F_r492 I_r492 := vr_d (vr_root V_r491.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r493 : List (ℕ × ℕ) := F_r492 ++ [(29, 1)]
noncomputable def I_r493 : List (ℕ × ℕ) := mch I_r492 29 1
private theorem R_r493 : VR F_r493 I_r493 := vr_d R_r492 pq29 (by decide +kernel) (by decide) rfl
private def c_w237 : PLift (GW 3 F_r493 31 0 I_r493 [] = true) := ⟨by decide +kernel⟩
private lemma n233 (hP : PatsOK PATS) : Ext F_r493 31 0 3 :=
  (runV hP R_r493 c_w237.down (by decide) (by decide))

private def F_r494 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 4)]
private def I_r494 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r494)
private def V_r494 : PLift (RootS F_r494 F_r494 I_r494 = true) := ⟨by decide +kernel⟩
noncomputable def F_r495 : List (ℕ × ℕ) := F_r494 ++ [(17, 3)]
noncomputable def I_r495 : List (ℕ × ℕ) := mch I_r494 17 3
private theorem R_r495 : VR F_r495 I_r495 := vr_d (vr_root V_r494.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r496 : List (ℕ × ℕ) := F_r495 ++ [(23, 1)]
noncomputable def I_r496 : List (ℕ × ℕ) := mch I_r495 23 1
private theorem R_r496 : VR F_r496 I_r496 := vr_d R_r495 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r497 : List (ℕ × ℕ) := F_r496 ++ [(29, 1)]
noncomputable def I_r497 : List (ℕ × ℕ) := mch I_r496 29 1
private theorem R_r497 : VR F_r497 I_r497 := vr_d R_r496 pq29 (by decide +kernel) (by decide) rfl
private def c_w238 : PLift (GW 3 F_r497 31 0 I_r497 [] = true) := ⟨by decide +kernel⟩
private lemma n234 (hP : PatsOK PATS) : Ext F_r497 31 0 3 :=
  (runV hP R_r497 c_w238.down (by decide) (by decide))

private def F_r498 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 5), (17, 1)]
private def I_r498 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r498)
private def V_r498 : PLift (RootS F_r498 F_r498 I_r498 = true) := ⟨by decide +kernel⟩
noncomputable def F_r499 : List (ℕ × ℕ) := F_r498 ++ [(23, 1)]
noncomputable def I_r499 : List (ℕ × ℕ) := mch I_r498 23 1
private theorem R_r499 : VR F_r499 I_r499 := vr_d (vr_root V_r498.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r500 : List (ℕ × ℕ) := F_r499 ++ [(29, 1)]
noncomputable def I_r500 : List (ℕ × ℕ) := mch I_r499 29 1
private theorem R_r500 : VR F_r500 I_r500 := vr_d R_r499 pq29 (by decide +kernel) (by decide) rfl
private def c_w239 : PLift (GW 3 F_r500 31 0 I_r500 [] = true) := ⟨by decide +kernel⟩
private lemma n235 (hP : PatsOK PATS) : Ext F_r500 31 0 3 :=
  (runV hP R_r500 c_w239.down (by decide) (by decide))

private def F_r501 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 5)]
private def I_r501 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r501)
private def V_r501 : PLift (RootS F_r501 F_r501 I_r501 = true) := ⟨by decide +kernel⟩
noncomputable def F_r502 : List (ℕ × ℕ) := F_r501 ++ [(17, 2)]
noncomputable def I_r502 : List (ℕ × ℕ) := mch I_r501 17 2
private theorem R_r502 : VR F_r502 I_r502 := vr_d (vr_root V_r501.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r503 : List (ℕ × ℕ) := F_r502 ++ [(23, 1)]
noncomputable def I_r503 : List (ℕ × ℕ) := mch I_r502 23 1
private theorem R_r503 : VR F_r503 I_r503 := vr_d R_r502 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r504 : List (ℕ × ℕ) := F_r503 ++ [(29, 1)]
noncomputable def I_r504 : List (ℕ × ℕ) := mch I_r503 29 1
private theorem R_r504 : VR F_r504 I_r504 := vr_d R_r503 pq29 (by decide +kernel) (by decide) rfl
private def c_w240 : PLift (GW 3 F_r504 31 0 I_r504 [] = true) := ⟨by decide +kernel⟩
private lemma n236 (hP : PatsOK PATS) : Ext F_r504 31 0 3 :=
  (runV hP R_r504 c_w240.down (by decide) (by decide))

noncomputable def F_r505 : List (ℕ × ℕ) := F_r501 ++ [(17, 3)]
noncomputable def I_r505 : List (ℕ × ℕ) := mch I_r501 17 3
private theorem R_r505 : VR F_r505 I_r505 := vr_d (vr_root V_r501.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r506 : List (ℕ × ℕ) := F_r505 ++ [(23, 1)]
noncomputable def I_r506 : List (ℕ × ℕ) := mch I_r505 23 1
private theorem R_r506 : VR F_r506 I_r506 := vr_d R_r505 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r507 : List (ℕ × ℕ) := F_r506 ++ [(29, 1)]
noncomputable def I_r507 : List (ℕ × ℕ) := mch I_r506 29 1
private theorem R_r507 : VR F_r507 I_r507 := vr_d R_r506 pq29 (by decide +kernel) (by decide) rfl
private def c_w241 : PLift (GW 3 F_r507 31 0 I_r507 [] = true) := ⟨by decide +kernel⟩
private lemma n237 (hP : PatsOK PATS) : Ext F_r507 31 0 3 :=
  (runV hP R_r507 c_w241.down (by decide) (by decide))

private def F_r508 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 6), (17, 1)]
private def I_r508 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r508)
private def V_r508 : PLift (RootS F_r508 F_r508 I_r508 = true) := ⟨by decide +kernel⟩
noncomputable def F_r509 : List (ℕ × ℕ) := F_r508 ++ [(23, 1)]
noncomputable def I_r509 : List (ℕ × ℕ) := mch I_r508 23 1
private theorem R_r509 : VR F_r509 I_r509 := vr_d (vr_root V_r508.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r510 : List (ℕ × ℕ) := F_r509 ++ [(29, 1)]
noncomputable def I_r510 : List (ℕ × ℕ) := mch I_r509 29 1
private theorem R_r510 : VR F_r510 I_r510 := vr_d R_r509 pq29 (by decide +kernel) (by decide) rfl
private def c_w242 : PLift (GW 3 F_r510 31 0 I_r510 [] = true) := ⟨by decide +kernel⟩
private lemma n238 (hP : PatsOK PATS) : Ext F_r510 31 0 3 :=
  (runV hP R_r510 c_w242.down (by decide) (by decide))

private def F_r511 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 6)]
private def I_r511 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r511)
private def V_r511 : PLift (RootS F_r511 F_r511 I_r511 = true) := ⟨by decide +kernel⟩
noncomputable def F_r512 : List (ℕ × ℕ) := F_r511 ++ [(17, 2)]
noncomputable def I_r512 : List (ℕ × ℕ) := mch I_r511 17 2
private theorem R_r512 : VR F_r512 I_r512 := vr_d (vr_root V_r511.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r513 : List (ℕ × ℕ) := F_r512 ++ [(23, 1)]
noncomputable def I_r513 : List (ℕ × ℕ) := mch I_r512 23 1
private theorem R_r513 : VR F_r513 I_r513 := vr_d R_r512 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r514 : List (ℕ × ℕ) := F_r513 ++ [(29, 1)]
noncomputable def I_r514 : List (ℕ × ℕ) := mch I_r513 29 1
private theorem R_r514 : VR F_r514 I_r514 := vr_d R_r513 pq29 (by decide +kernel) (by decide) rfl
private def c_w243 : PLift (GW 3 F_r514 31 0 I_r514 [] = true) := ⟨by decide +kernel⟩
private lemma n239 (hP : PatsOK PATS) : Ext F_r514 31 0 3 :=
  (runV hP R_r514 c_w243.down (by decide) (by decide))

private def F_r515 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 7), (17, 1)]
private def I_r515 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r515)
private def V_r515 : PLift (RootS F_r515 F_r515 I_r515 = true) := ⟨by decide +kernel⟩
noncomputable def F_r516 : List (ℕ × ℕ) := F_r515 ++ [(23, 1)]
noncomputable def I_r516 : List (ℕ × ℕ) := mch I_r515 23 1
private theorem R_r516 : VR F_r516 I_r516 := vr_d (vr_root V_r515.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r517 : List (ℕ × ℕ) := F_r516 ++ [(29, 1)]
noncomputable def I_r517 : List (ℕ × ℕ) := mch I_r516 29 1
private theorem R_r517 : VR F_r517 I_r517 := vr_d R_r516 pq29 (by decide +kernel) (by decide) rfl
private def c_w244 : PLift (GW 3 F_r517 31 0 I_r517 [] = true) := ⟨by decide +kernel⟩
private lemma n240 (hP : PatsOK PATS) : Ext F_r517 31 0 3 :=
  (runV hP R_r517 c_w244.down (by decide) (by decide))

private def F_r518 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 1), (17, 1), (23, 1)]
private def I_r518 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r518)
private def V_r518 : PLift (RootS F_r518 F_r518 I_r518 = true) := ⟨by decide +kernel⟩
noncomputable def F_r519 : List (ℕ × ℕ) := F_r518 ++ [(29, 1)]
noncomputable def I_r519 : List (ℕ × ℕ) := mch I_r518 29 1
private theorem R_r519 : VR F_r519 I_r519 := vr_d (vr_root V_r518.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w245 : PLift (GW 3 F_r519 31 0 I_r519 [] = true) := ⟨by decide +kernel⟩
private lemma n241 (hP : PatsOK PATS) : Ext F_r519 31 0 3 :=
  (runV hP R_r519 c_w245.down (by decide) (by decide))

private def F_r520 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 1), (17, 2), (23, 1)]
private def I_r520 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r520)
private def V_r520 : PLift (RootS F_r520 F_r520 I_r520 = true) := ⟨by decide +kernel⟩
noncomputable def F_r521 : List (ℕ × ℕ) := F_r520 ++ [(29, 1)]
noncomputable def I_r521 : List (ℕ × ℕ) := mch I_r520 29 1
private theorem R_r521 : VR F_r521 I_r521 := vr_d (vr_root V_r520.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w246 : PLift (GW 3 F_r521 31 0 I_r521 [] = true) := ⟨by decide +kernel⟩
private lemma n242 (hP : PatsOK PATS) : Ext F_r521 31 0 3 :=
  (runV hP R_r521 c_w246.down (by decide) (by decide))

private def F_r522 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 1), (17, 3)]
private def I_r522 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r522)
private def V_r522 : PLift (RootS F_r522 F_r522 I_r522 = true) := ⟨by decide +kernel⟩
noncomputable def F_r523 : List (ℕ × ℕ) := F_r522 ++ [(23, 1)]
noncomputable def I_r523 : List (ℕ × ℕ) := mch I_r522 23 1
private theorem R_r523 : VR F_r523 I_r523 := vr_d (vr_root V_r522.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r524 : List (ℕ × ℕ) := F_r523 ++ [(29, 1)]
noncomputable def I_r524 : List (ℕ × ℕ) := mch I_r523 29 1
private theorem R_r524 : VR F_r524 I_r524 := vr_d R_r523 pq29 (by decide +kernel) (by decide) rfl
private def c_w247 : PLift (GW 3 F_r524 31 0 I_r524 [] = true) := ⟨by decide +kernel⟩
private lemma n243 (hP : PatsOK PATS) : Ext F_r524 31 0 3 :=
  (runV hP R_r524 c_w247.down (by decide) (by decide))

private def F_r525 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 1), (17, 4)]
private def I_r525 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r525)
private def V_r525 : PLift (RootS F_r525 F_r525 I_r525 = true) := ⟨by decide +kernel⟩
noncomputable def F_r526 : List (ℕ × ℕ) := F_r525 ++ [(23, 1)]
noncomputable def I_r526 : List (ℕ × ℕ) := mch I_r525 23 1
private theorem R_r526 : VR F_r526 I_r526 := vr_d (vr_root V_r525.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r527 : List (ℕ × ℕ) := F_r526 ++ [(29, 1)]
noncomputable def I_r527 : List (ℕ × ℕ) := mch I_r526 29 1
private theorem R_r527 : VR F_r527 I_r527 := vr_d R_r526 pq29 (by decide +kernel) (by decide) rfl
private def c_w248 : PLift (GW 3 F_r527 31 0 I_r527 [] = true) := ⟨by decide +kernel⟩
private lemma n244 (hP : PatsOK PATS) : Ext F_r527 31 0 3 :=
  (runV hP R_r527 c_w248.down (by decide) (by decide))

private def F_r528 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 1), (17, 5)]
private def I_r528 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r528)
private def V_r528 : PLift (RootS F_r528 F_r528 I_r528 = true) := ⟨by decide +kernel⟩
noncomputable def F_r529 : List (ℕ × ℕ) := F_r528 ++ [(23, 1)]
noncomputable def I_r529 : List (ℕ × ℕ) := mch I_r528 23 1
private theorem R_r529 : VR F_r529 I_r529 := vr_d (vr_root V_r528.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r530 : List (ℕ × ℕ) := F_r529 ++ [(29, 1)]
noncomputable def I_r530 : List (ℕ × ℕ) := mch I_r529 29 1
private theorem R_r530 : VR F_r530 I_r530 := vr_d R_r529 pq29 (by decide +kernel) (by decide) rfl
private def c_w249 : PLift (GW 3 F_r530 31 0 I_r530 [] = true) := ⟨by decide +kernel⟩
private lemma n245 (hP : PatsOK PATS) : Ext F_r530 31 0 3 :=
  (runV hP R_r530 c_w249.down (by decide) (by decide))

private def F_r531 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 2), (17, 1), (23, 1)]
private def I_r531 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r531)
private def V_r531 : PLift (RootS F_r531 F_r531 I_r531 = true) := ⟨by decide +kernel⟩
noncomputable def F_r532 : List (ℕ × ℕ) := F_r531 ++ [(29, 1)]
noncomputable def I_r532 : List (ℕ × ℕ) := mch I_r531 29 1
private theorem R_r532 : VR F_r532 I_r532 := vr_d (vr_root V_r531.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w250 : PLift (GW 3 F_r532 31 0 I_r532 [] = true) := ⟨by decide +kernel⟩
private lemma n246 (hP : PatsOK PATS) : Ext F_r532 31 0 3 :=
  (runV hP R_r532 c_w250.down (by decide) (by decide))

private def F_r533 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 2), (17, 2)]
private def I_r533 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r533)
private def V_r533 : PLift (RootS F_r533 F_r533 I_r533 = true) := ⟨by decide +kernel⟩
noncomputable def F_r534 : List (ℕ × ℕ) := F_r533 ++ [(23, 1)]
noncomputable def I_r534 : List (ℕ × ℕ) := mch I_r533 23 1
private theorem R_r534 : VR F_r534 I_r534 := vr_d (vr_root V_r533.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r535 : List (ℕ × ℕ) := F_r534 ++ [(29, 1)]
noncomputable def I_r535 : List (ℕ × ℕ) := mch I_r534 29 1
private theorem R_r535 : VR F_r535 I_r535 := vr_d R_r534 pq29 (by decide +kernel) (by decide) rfl
private def c_w251 : PLift (GW 3 F_r535 31 0 I_r535 [] = true) := ⟨by decide +kernel⟩
private lemma n247 (hP : PatsOK PATS) : Ext F_r535 31 0 3 :=
  (runV hP R_r535 c_w251.down (by decide) (by decide))

private def F_r536 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 2), (17, 3)]
private def I_r536 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r536)
private def V_r536 : PLift (RootS F_r536 F_r536 I_r536 = true) := ⟨by decide +kernel⟩
noncomputable def F_r537 : List (ℕ × ℕ) := F_r536 ++ [(23, 1)]
noncomputable def I_r537 : List (ℕ × ℕ) := mch I_r536 23 1
private theorem R_r537 : VR F_r537 I_r537 := vr_d (vr_root V_r536.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r538 : List (ℕ × ℕ) := F_r537 ++ [(29, 1)]
noncomputable def I_r538 : List (ℕ × ℕ) := mch I_r537 29 1
private theorem R_r538 : VR F_r538 I_r538 := vr_d R_r537 pq29 (by decide +kernel) (by decide) rfl
private def c_w252 : PLift (GW 3 F_r538 31 0 I_r538 [] = true) := ⟨by decide +kernel⟩
private lemma n248 (hP : PatsOK PATS) : Ext F_r538 31 0 3 :=
  (runV hP R_r538 c_w252.down (by decide) (by decide))

private def F_r539 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 2)]
private def I_r539 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r539)
private def V_r539 : PLift (RootS F_r539 F_r539 I_r539 = true) := ⟨by decide +kernel⟩
noncomputable def F_r540 : List (ℕ × ℕ) := F_r539 ++ [(17, 4)]
noncomputable def I_r540 : List (ℕ × ℕ) := mch I_r539 17 4
private theorem R_r540 : VR F_r540 I_r540 := vr_d (vr_root V_r539.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r541 : List (ℕ × ℕ) := F_r540 ++ [(23, 1)]
noncomputable def I_r541 : List (ℕ × ℕ) := mch I_r540 23 1
private theorem R_r541 : VR F_r541 I_r541 := vr_d R_r540 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r542 : List (ℕ × ℕ) := F_r541 ++ [(29, 1)]
noncomputable def I_r542 : List (ℕ × ℕ) := mch I_r541 29 1
private theorem R_r542 : VR F_r542 I_r542 := vr_d R_r541 pq29 (by decide +kernel) (by decide) rfl
private def c_w253 : PLift (GW 3 F_r542 31 0 I_r542 [] = true) := ⟨by decide +kernel⟩
private lemma n249 (hP : PatsOK PATS) : Ext F_r542 31 0 3 :=
  (runV hP R_r542 c_w253.down (by decide) (by decide))

private def F_r543 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 3), (17, 1)]
private def I_r543 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r543)
private def V_r543 : PLift (RootS F_r543 F_r543 I_r543 = true) := ⟨by decide +kernel⟩
noncomputable def F_r544 : List (ℕ × ℕ) := F_r543 ++ [(23, 1)]
noncomputable def I_r544 : List (ℕ × ℕ) := mch I_r543 23 1
private theorem R_r544 : VR F_r544 I_r544 := vr_d (vr_root V_r543.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r545 : List (ℕ × ℕ) := F_r544 ++ [(29, 1)]
noncomputable def I_r545 : List (ℕ × ℕ) := mch I_r544 29 1
private theorem R_r545 : VR F_r545 I_r545 := vr_d R_r544 pq29 (by decide +kernel) (by decide) rfl
private def c_w254 : PLift (GW 3 F_r545 31 0 I_r545 [] = true) := ⟨by decide +kernel⟩
private lemma n250 (hP : PatsOK PATS) : Ext F_r545 31 0 3 :=
  (runV hP R_r545 c_w254.down (by decide) (by decide))

private def F_r546 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 3), (17, 2)]
private def I_r546 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r546)
private def V_r546 : PLift (RootS F_r546 F_r546 I_r546 = true) := ⟨by decide +kernel⟩
noncomputable def F_r547 : List (ℕ × ℕ) := F_r546 ++ [(23, 1)]
noncomputable def I_r547 : List (ℕ × ℕ) := mch I_r546 23 1
private theorem R_r547 : VR F_r547 I_r547 := vr_d (vr_root V_r546.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r548 : List (ℕ × ℕ) := F_r547 ++ [(29, 1)]
noncomputable def I_r548 : List (ℕ × ℕ) := mch I_r547 29 1
private theorem R_r548 : VR F_r548 I_r548 := vr_d R_r547 pq29 (by decide +kernel) (by decide) rfl
private def c_w255 : PLift (GW 3 F_r548 31 0 I_r548 [] = true) := ⟨by decide +kernel⟩
private lemma n251 (hP : PatsOK PATS) : Ext F_r548 31 0 3 :=
  (runV hP R_r548 c_w255.down (by decide) (by decide))

private def F_r549 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 3)]
private def I_r549 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r549)
private def V_r549 : PLift (RootS F_r549 F_r549 I_r549 = true) := ⟨by decide +kernel⟩
noncomputable def F_r550 : List (ℕ × ℕ) := F_r549 ++ [(17, 3)]
noncomputable def I_r550 : List (ℕ × ℕ) := mch I_r549 17 3
private theorem R_r550 : VR F_r550 I_r550 := vr_d (vr_root V_r549.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r551 : List (ℕ × ℕ) := F_r550 ++ [(23, 1)]
noncomputable def I_r551 : List (ℕ × ℕ) := mch I_r550 23 1
private theorem R_r551 : VR F_r551 I_r551 := vr_d R_r550 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r552 : List (ℕ × ℕ) := F_r551 ++ [(29, 1)]
noncomputable def I_r552 : List (ℕ × ℕ) := mch I_r551 29 1
private theorem R_r552 : VR F_r552 I_r552 := vr_d R_r551 pq29 (by decide +kernel) (by decide) rfl
private def c_w256 : PLift (GW 3 F_r552 31 0 I_r552 [] = true) := ⟨by decide +kernel⟩
private lemma n252 (hP : PatsOK PATS) : Ext F_r552 31 0 3 :=
  (runV hP R_r552 c_w256.down (by decide) (by decide))

noncomputable def F_r553 : List (ℕ × ℕ) := F_r549 ++ [(17, 4)]
noncomputable def I_r553 : List (ℕ × ℕ) := mch I_r549 17 4
private theorem R_r553 : VR F_r553 I_r553 := vr_d (vr_root V_r549.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r554 : List (ℕ × ℕ) := F_r553 ++ [(23, 1)]
noncomputable def I_r554 : List (ℕ × ℕ) := mch I_r553 23 1
private theorem R_r554 : VR F_r554 I_r554 := vr_d R_r553 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r555 : List (ℕ × ℕ) := F_r554 ++ [(29, 1)]
noncomputable def I_r555 : List (ℕ × ℕ) := mch I_r554 29 1
private theorem R_r555 : VR F_r555 I_r555 := vr_d R_r554 pq29 (by decide +kernel) (by decide) rfl
private def c_w257 : PLift (GW 3 F_r555 31 0 I_r555 [] = true) := ⟨by decide +kernel⟩
private lemma n253 (hP : PatsOK PATS) : Ext F_r555 31 0 3 :=
  (runV hP R_r555 c_w257.down (by decide) (by decide))

private def F_r556 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 4), (17, 1)]
private def I_r556 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r556)
private def V_r556 : PLift (RootS F_r556 F_r556 I_r556 = true) := ⟨by decide +kernel⟩
noncomputable def F_r557 : List (ℕ × ℕ) := F_r556 ++ [(23, 1)]
noncomputable def I_r557 : List (ℕ × ℕ) := mch I_r556 23 1
private theorem R_r557 : VR F_r557 I_r557 := vr_d (vr_root V_r556.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r558 : List (ℕ × ℕ) := F_r557 ++ [(29, 1)]
noncomputable def I_r558 : List (ℕ × ℕ) := mch I_r557 29 1
private theorem R_r558 : VR F_r558 I_r558 := vr_d R_r557 pq29 (by decide +kernel) (by decide) rfl
private def c_w258 : PLift (GW 3 F_r558 31 0 I_r558 [] = true) := ⟨by decide +kernel⟩
private lemma n254 (hP : PatsOK PATS) : Ext F_r558 31 0 3 :=
  (runV hP R_r558 c_w258.down (by decide) (by decide))

private def F_r559 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 4)]
private def I_r559 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r559)
private def V_r559 : PLift (RootS F_r559 F_r559 I_r559 = true) := ⟨by decide +kernel⟩
noncomputable def F_r560 : List (ℕ × ℕ) := F_r559 ++ [(17, 2)]
noncomputable def I_r560 : List (ℕ × ℕ) := mch I_r559 17 2
private theorem R_r560 : VR F_r560 I_r560 := vr_d (vr_root V_r559.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r561 : List (ℕ × ℕ) := F_r560 ++ [(23, 1)]
noncomputable def I_r561 : List (ℕ × ℕ) := mch I_r560 23 1
private theorem R_r561 : VR F_r561 I_r561 := vr_d R_r560 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r562 : List (ℕ × ℕ) := F_r561 ++ [(29, 1)]
noncomputable def I_r562 : List (ℕ × ℕ) := mch I_r561 29 1
private theorem R_r562 : VR F_r562 I_r562 := vr_d R_r561 pq29 (by decide +kernel) (by decide) rfl
private def c_w259 : PLift (GW 3 F_r562 31 0 I_r562 [] = true) := ⟨by decide +kernel⟩
private lemma n255 (hP : PatsOK PATS) : Ext F_r562 31 0 3 :=
  (runV hP R_r562 c_w259.down (by decide) (by decide))

noncomputable def F_r563 : List (ℕ × ℕ) := F_r559 ++ [(17, 3)]
noncomputable def I_r563 : List (ℕ × ℕ) := mch I_r559 17 3
private theorem R_r563 : VR F_r563 I_r563 := vr_d (vr_root V_r559.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r564 : List (ℕ × ℕ) := F_r563 ++ [(23, 1)]
noncomputable def I_r564 : List (ℕ × ℕ) := mch I_r563 23 1
private theorem R_r564 : VR F_r564 I_r564 := vr_d R_r563 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r565 : List (ℕ × ℕ) := F_r564 ++ [(29, 1)]
noncomputable def I_r565 : List (ℕ × ℕ) := mch I_r564 29 1
private theorem R_r565 : VR F_r565 I_r565 := vr_d R_r564 pq29 (by decide +kernel) (by decide) rfl
private def c_w260 : PLift (GW 3 F_r565 31 0 I_r565 [] = true) := ⟨by decide +kernel⟩
private lemma n256 (hP : PatsOK PATS) : Ext F_r565 31 0 3 :=
  (runV hP R_r565 c_w260.down (by decide) (by decide))

private def F_r566 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 5), (17, 1)]
private def I_r566 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r566)
private def V_r566 : PLift (RootS F_r566 F_r566 I_r566 = true) := ⟨by decide +kernel⟩
noncomputable def F_r567 : List (ℕ × ℕ) := F_r566 ++ [(23, 1)]
noncomputable def I_r567 : List (ℕ × ℕ) := mch I_r566 23 1
private theorem R_r567 : VR F_r567 I_r567 := vr_d (vr_root V_r566.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r568 : List (ℕ × ℕ) := F_r567 ++ [(29, 1)]
noncomputable def I_r568 : List (ℕ × ℕ) := mch I_r567 29 1
private theorem R_r568 : VR F_r568 I_r568 := vr_d R_r567 pq29 (by decide +kernel) (by decide) rfl
private def c_w261 : PLift (GW 3 F_r568 31 0 I_r568 [] = true) := ⟨by decide +kernel⟩
private lemma n257 (hP : PatsOK PATS) : Ext F_r568 31 0 3 :=
  (runV hP R_r568 c_w261.down (by decide) (by decide))

private def F_r569 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 5)]
private def I_r569 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r569)
private def V_r569 : PLift (RootS F_r569 F_r569 I_r569 = true) := ⟨by decide +kernel⟩
noncomputable def F_r570 : List (ℕ × ℕ) := F_r569 ++ [(17, 2)]
noncomputable def I_r570 : List (ℕ × ℕ) := mch I_r569 17 2
private theorem R_r570 : VR F_r570 I_r570 := vr_d (vr_root V_r569.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r571 : List (ℕ × ℕ) := F_r570 ++ [(23, 1)]
noncomputable def I_r571 : List (ℕ × ℕ) := mch I_r570 23 1
private theorem R_r571 : VR F_r571 I_r571 := vr_d R_r570 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r572 : List (ℕ × ℕ) := F_r571 ++ [(29, 1)]
noncomputable def I_r572 : List (ℕ × ℕ) := mch I_r571 29 1
private theorem R_r572 : VR F_r572 I_r572 := vr_d R_r571 pq29 (by decide +kernel) (by decide) rfl
private def c_w262 : PLift (GW 3 F_r572 31 0 I_r572 [] = true) := ⟨by decide +kernel⟩
private lemma n258 (hP : PatsOK PATS) : Ext F_r572 31 0 3 :=
  (runV hP R_r572 c_w262.down (by decide) (by decide))

private def F_r573 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 6), (17, 1)]
private def I_r573 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r573)
private def V_r573 : PLift (RootS F_r573 F_r573 I_r573 = true) := ⟨by decide +kernel⟩
noncomputable def F_r574 : List (ℕ × ℕ) := F_r573 ++ [(23, 1)]
noncomputable def I_r574 : List (ℕ × ℕ) := mch I_r573 23 1
private theorem R_r574 : VR F_r574 I_r574 := vr_d (vr_root V_r573.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r575 : List (ℕ × ℕ) := F_r574 ++ [(29, 1)]
noncomputable def I_r575 : List (ℕ × ℕ) := mch I_r574 29 1
private theorem R_r575 : VR F_r575 I_r575 := vr_d R_r574 pq29 (by decide +kernel) (by decide) rfl
private def c_w263 : PLift (GW 3 F_r575 31 0 I_r575 [] = true) := ⟨by decide +kernel⟩
private lemma n259 (hP : PatsOK PATS) : Ext F_r575 31 0 3 :=
  (runV hP R_r575 c_w263.down (by decide) (by decide))

private def F_r576 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 1), (17, 1), (23, 1)]
private def I_r576 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r576)
private def V_r576 : PLift (RootS F_r576 F_r576 I_r576 = true) := ⟨by decide +kernel⟩
noncomputable def F_r577 : List (ℕ × ℕ) := F_r576 ++ [(29, 1)]
noncomputable def I_r577 : List (ℕ × ℕ) := mch I_r576 29 1
private theorem R_r577 : VR F_r577 I_r577 := vr_d (vr_root V_r576.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w264 : PLift (GW 3 F_r577 31 0 I_r577 [] = true) := ⟨by decide +kernel⟩
private lemma n260 (hP : PatsOK PATS) : Ext F_r577 31 0 3 :=
  (runV hP R_r577 c_w264.down (by decide) (by decide))

private def F_r578 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 1), (17, 2), (23, 1)]
private def I_r578 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r578)
private def V_r578 : PLift (RootS F_r578 F_r578 I_r578 = true) := ⟨by decide +kernel⟩
noncomputable def F_r579 : List (ℕ × ℕ) := F_r578 ++ [(29, 1)]
noncomputable def I_r579 : List (ℕ × ℕ) := mch I_r578 29 1
private theorem R_r579 : VR F_r579 I_r579 := vr_d (vr_root V_r578.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w265 : PLift (GW 3 F_r579 31 0 I_r579 [] = true) := ⟨by decide +kernel⟩
private lemma n261 (hP : PatsOK PATS) : Ext F_r579 31 0 3 :=
  (runV hP R_r579 c_w265.down (by decide) (by decide))

private def F_r580 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 1), (17, 3)]
private def I_r580 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r580)
private def V_r580 : PLift (RootS F_r580 F_r580 I_r580 = true) := ⟨by decide +kernel⟩
noncomputable def F_r581 : List (ℕ × ℕ) := F_r580 ++ [(23, 1)]
noncomputable def I_r581 : List (ℕ × ℕ) := mch I_r580 23 1
private theorem R_r581 : VR F_r581 I_r581 := vr_d (vr_root V_r580.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r582 : List (ℕ × ℕ) := F_r581 ++ [(29, 1)]
noncomputable def I_r582 : List (ℕ × ℕ) := mch I_r581 29 1
private theorem R_r582 : VR F_r582 I_r582 := vr_d R_r581 pq29 (by decide +kernel) (by decide) rfl
private def c_w266 : PLift (GW 3 F_r582 31 0 I_r582 [] = true) := ⟨by decide +kernel⟩
private lemma n262 (hP : PatsOK PATS) : Ext F_r582 31 0 3 :=
  (runV hP R_r582 c_w266.down (by decide) (by decide))

private def F_r583 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 1), (17, 4)]
private def I_r583 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r583)
private def V_r583 : PLift (RootS F_r583 F_r583 I_r583 = true) := ⟨by decide +kernel⟩
noncomputable def F_r584 : List (ℕ × ℕ) := F_r583 ++ [(23, 1)]
noncomputable def I_r584 : List (ℕ × ℕ) := mch I_r583 23 1
private theorem R_r584 : VR F_r584 I_r584 := vr_d (vr_root V_r583.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r585 : List (ℕ × ℕ) := F_r584 ++ [(29, 1)]
noncomputable def I_r585 : List (ℕ × ℕ) := mch I_r584 29 1
private theorem R_r585 : VR F_r585 I_r585 := vr_d R_r584 pq29 (by decide +kernel) (by decide) rfl
private def c_w267 : PLift (GW 3 F_r585 31 0 I_r585 [] = true) := ⟨by decide +kernel⟩
private lemma n263 (hP : PatsOK PATS) : Ext F_r585 31 0 3 :=
  (runV hP R_r585 c_w267.down (by decide) (by decide))

private def F_r586 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 1), (17, 5)]
private def I_r586 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r586)
private def V_r586 : PLift (RootS F_r586 F_r586 I_r586 = true) := ⟨by decide +kernel⟩
noncomputable def F_r587 : List (ℕ × ℕ) := F_r586 ++ [(23, 1)]
noncomputable def I_r587 : List (ℕ × ℕ) := mch I_r586 23 1
private theorem R_r587 : VR F_r587 I_r587 := vr_d (vr_root V_r586.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r588 : List (ℕ × ℕ) := F_r587 ++ [(29, 1)]
noncomputable def I_r588 : List (ℕ × ℕ) := mch I_r587 29 1
private theorem R_r588 : VR F_r588 I_r588 := vr_d R_r587 pq29 (by decide +kernel) (by decide) rfl
private def c_w268 : PLift (GW 3 F_r588 31 0 I_r588 [] = true) := ⟨by decide +kernel⟩
private lemma n264 (hP : PatsOK PATS) : Ext F_r588 31 0 3 :=
  (runV hP R_r588 c_w268.down (by decide) (by decide))

private def F_r589 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 2), (17, 1), (23, 1)]
private def I_r589 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r589)
private def V_r589 : PLift (RootS F_r589 F_r589 I_r589 = true) := ⟨by decide +kernel⟩
noncomputable def F_r590 : List (ℕ × ℕ) := F_r589 ++ [(29, 1)]
noncomputable def I_r590 : List (ℕ × ℕ) := mch I_r589 29 1
private theorem R_r590 : VR F_r590 I_r590 := vr_d (vr_root V_r589.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w269 : PLift (GW 3 F_r590 31 0 I_r590 [] = true) := ⟨by decide +kernel⟩
private lemma n265 (hP : PatsOK PATS) : Ext F_r590 31 0 3 :=
  (runV hP R_r590 c_w269.down (by decide) (by decide))

private def F_r591 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 2), (17, 2)]
private def I_r591 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r591)
private def V_r591 : PLift (RootS F_r591 F_r591 I_r591 = true) := ⟨by decide +kernel⟩
noncomputable def F_r592 : List (ℕ × ℕ) := F_r591 ++ [(23, 1)]
noncomputable def I_r592 : List (ℕ × ℕ) := mch I_r591 23 1
private theorem R_r592 : VR F_r592 I_r592 := vr_d (vr_root V_r591.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r593 : List (ℕ × ℕ) := F_r592 ++ [(29, 1)]
noncomputable def I_r593 : List (ℕ × ℕ) := mch I_r592 29 1
private theorem R_r593 : VR F_r593 I_r593 := vr_d R_r592 pq29 (by decide +kernel) (by decide) rfl
private def c_w270 : PLift (GW 3 F_r593 31 0 I_r593 [] = true) := ⟨by decide +kernel⟩
private lemma n266 (hP : PatsOK PATS) : Ext F_r593 31 0 3 :=
  (runV hP R_r593 c_w270.down (by decide) (by decide))

private def F_r594 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 2), (17, 3)]
private def I_r594 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r594)
private def V_r594 : PLift (RootS F_r594 F_r594 I_r594 = true) := ⟨by decide +kernel⟩
noncomputable def F_r595 : List (ℕ × ℕ) := F_r594 ++ [(23, 1)]
noncomputable def I_r595 : List (ℕ × ℕ) := mch I_r594 23 1
private theorem R_r595 : VR F_r595 I_r595 := vr_d (vr_root V_r594.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r596 : List (ℕ × ℕ) := F_r595 ++ [(29, 1)]
noncomputable def I_r596 : List (ℕ × ℕ) := mch I_r595 29 1
private theorem R_r596 : VR F_r596 I_r596 := vr_d R_r595 pq29 (by decide +kernel) (by decide) rfl
private def c_w271 : PLift (GW 3 F_r596 31 0 I_r596 [] = true) := ⟨by decide +kernel⟩
private lemma n267 (hP : PatsOK PATS) : Ext F_r596 31 0 3 :=
  (runV hP R_r596 c_w271.down (by decide) (by decide))

private def F_r597 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 2)]
private def I_r597 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r597)
private def V_r597 : PLift (RootS F_r597 F_r597 I_r597 = true) := ⟨by decide +kernel⟩
noncomputable def F_r598 : List (ℕ × ℕ) := F_r597 ++ [(17, 4)]
noncomputable def I_r598 : List (ℕ × ℕ) := mch I_r597 17 4
private theorem R_r598 : VR F_r598 I_r598 := vr_d (vr_root V_r597.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r599 : List (ℕ × ℕ) := F_r598 ++ [(23, 1)]
noncomputable def I_r599 : List (ℕ × ℕ) := mch I_r598 23 1
private theorem R_r599 : VR F_r599 I_r599 := vr_d R_r598 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r600 : List (ℕ × ℕ) := F_r599 ++ [(29, 1)]
noncomputable def I_r600 : List (ℕ × ℕ) := mch I_r599 29 1
private theorem R_r600 : VR F_r600 I_r600 := vr_d R_r599 pq29 (by decide +kernel) (by decide) rfl
private def c_w272 : PLift (GW 3 F_r600 31 0 I_r600 [] = true) := ⟨by decide +kernel⟩
private lemma n268 (hP : PatsOK PATS) : Ext F_r600 31 0 3 :=
  (runV hP R_r600 c_w272.down (by decide) (by decide))

private def F_r601 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 3), (17, 1)]
private def I_r601 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r601)
private def V_r601 : PLift (RootS F_r601 F_r601 I_r601 = true) := ⟨by decide +kernel⟩
noncomputable def F_r602 : List (ℕ × ℕ) := F_r601 ++ [(23, 1)]
noncomputable def I_r602 : List (ℕ × ℕ) := mch I_r601 23 1
private theorem R_r602 : VR F_r602 I_r602 := vr_d (vr_root V_r601.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r603 : List (ℕ × ℕ) := F_r602 ++ [(29, 1)]
noncomputable def I_r603 : List (ℕ × ℕ) := mch I_r602 29 1
private theorem R_r603 : VR F_r603 I_r603 := vr_d R_r602 pq29 (by decide +kernel) (by decide) rfl
private def c_w273 : PLift (GW 3 F_r603 31 0 I_r603 [] = true) := ⟨by decide +kernel⟩
private lemma n269 (hP : PatsOK PATS) : Ext F_r603 31 0 3 :=
  (runV hP R_r603 c_w273.down (by decide) (by decide))

private def F_r604 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 3), (17, 2)]
private def I_r604 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r604)
private def V_r604 : PLift (RootS F_r604 F_r604 I_r604 = true) := ⟨by decide +kernel⟩
noncomputable def F_r605 : List (ℕ × ℕ) := F_r604 ++ [(23, 1)]
noncomputable def I_r605 : List (ℕ × ℕ) := mch I_r604 23 1
private theorem R_r605 : VR F_r605 I_r605 := vr_d (vr_root V_r604.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r606 : List (ℕ × ℕ) := F_r605 ++ [(29, 1)]
noncomputable def I_r606 : List (ℕ × ℕ) := mch I_r605 29 1
private theorem R_r606 : VR F_r606 I_r606 := vr_d R_r605 pq29 (by decide +kernel) (by decide) rfl
private def c_w274 : PLift (GW 3 F_r606 31 0 I_r606 [] = true) := ⟨by decide +kernel⟩
private lemma n270 (hP : PatsOK PATS) : Ext F_r606 31 0 3 :=
  (runV hP R_r606 c_w274.down (by decide) (by decide))

private def F_r607 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 3)]
private def I_r607 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r607)
private def V_r607 : PLift (RootS F_r607 F_r607 I_r607 = true) := ⟨by decide +kernel⟩
noncomputable def F_r608 : List (ℕ × ℕ) := F_r607 ++ [(17, 3)]
noncomputable def I_r608 : List (ℕ × ℕ) := mch I_r607 17 3
private theorem R_r608 : VR F_r608 I_r608 := vr_d (vr_root V_r607.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r609 : List (ℕ × ℕ) := F_r608 ++ [(23, 1)]
noncomputable def I_r609 : List (ℕ × ℕ) := mch I_r608 23 1
private theorem R_r609 : VR F_r609 I_r609 := vr_d R_r608 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r610 : List (ℕ × ℕ) := F_r609 ++ [(29, 1)]
noncomputable def I_r610 : List (ℕ × ℕ) := mch I_r609 29 1
private theorem R_r610 : VR F_r610 I_r610 := vr_d R_r609 pq29 (by decide +kernel) (by decide) rfl
private def c_w275 : PLift (GW 3 F_r610 31 0 I_r610 [] = true) := ⟨by decide +kernel⟩
private lemma n271 (hP : PatsOK PATS) : Ext F_r610 31 0 3 :=
  (runV hP R_r610 c_w275.down (by decide) (by decide))

private def F_r611 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 4), (17, 1)]
private def I_r611 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r611)
private def V_r611 : PLift (RootS F_r611 F_r611 I_r611 = true) := ⟨by decide +kernel⟩
noncomputable def F_r612 : List (ℕ × ℕ) := F_r611 ++ [(23, 1)]
noncomputable def I_r612 : List (ℕ × ℕ) := mch I_r611 23 1
private theorem R_r612 : VR F_r612 I_r612 := vr_d (vr_root V_r611.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r613 : List (ℕ × ℕ) := F_r612 ++ [(29, 1)]
noncomputable def I_r613 : List (ℕ × ℕ) := mch I_r612 29 1
private theorem R_r613 : VR F_r613 I_r613 := vr_d R_r612 pq29 (by decide +kernel) (by decide) rfl
private def c_w276 : PLift (GW 3 F_r613 31 0 I_r613 [] = true) := ⟨by decide +kernel⟩
private lemma n272 (hP : PatsOK PATS) : Ext F_r613 31 0 3 :=
  (runV hP R_r613 c_w276.down (by decide) (by decide))

private def F_r614 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 4)]
private def I_r614 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r614)
private def V_r614 : PLift (RootS F_r614 F_r614 I_r614 = true) := ⟨by decide +kernel⟩
noncomputable def F_r615 : List (ℕ × ℕ) := F_r614 ++ [(17, 2)]
noncomputable def I_r615 : List (ℕ × ℕ) := mch I_r614 17 2
private theorem R_r615 : VR F_r615 I_r615 := vr_d (vr_root V_r614.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r616 : List (ℕ × ℕ) := F_r615 ++ [(23, 1)]
noncomputable def I_r616 : List (ℕ × ℕ) := mch I_r615 23 1
private theorem R_r616 : VR F_r616 I_r616 := vr_d R_r615 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r617 : List (ℕ × ℕ) := F_r616 ++ [(29, 1)]
noncomputable def I_r617 : List (ℕ × ℕ) := mch I_r616 29 1
private theorem R_r617 : VR F_r617 I_r617 := vr_d R_r616 pq29 (by decide +kernel) (by decide) rfl
private def c_w277 : PLift (GW 3 F_r617 31 0 I_r617 [] = true) := ⟨by decide +kernel⟩
private lemma n273 (hP : PatsOK PATS) : Ext F_r617 31 0 3 :=
  (runV hP R_r617 c_w277.down (by decide) (by decide))

private def F_r618 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 5), (17, 1)]
private def I_r618 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r618)
private def V_r618 : PLift (RootS F_r618 F_r618 I_r618 = true) := ⟨by decide +kernel⟩
noncomputable def F_r619 : List (ℕ × ℕ) := F_r618 ++ [(23, 1)]
noncomputable def I_r619 : List (ℕ × ℕ) := mch I_r618 23 1
private theorem R_r619 : VR F_r619 I_r619 := vr_d (vr_root V_r618.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r620 : List (ℕ × ℕ) := F_r619 ++ [(29, 1)]
noncomputable def I_r620 : List (ℕ × ℕ) := mch I_r619 29 1
private theorem R_r620 : VR F_r620 I_r620 := vr_d R_r619 pq29 (by decide +kernel) (by decide) rfl
private def c_w278 : PLift (GW 3 F_r620 31 0 I_r620 [] = true) := ⟨by decide +kernel⟩
private lemma n274 (hP : PatsOK PATS) : Ext F_r620 31 0 3 :=
  (runV hP R_r620 c_w278.down (by decide) (by decide))

private def F_r621 : List (ℕ × ℕ) := [(3, 1), (7, 8), (11, 1), (17, 1), (23, 1)]
private def I_r621 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r621)
private def V_r621 : PLift (RootS F_r621 F_r621 I_r621 = true) := ⟨by decide +kernel⟩
noncomputable def F_r622 : List (ℕ × ℕ) := F_r621 ++ [(29, 1)]
noncomputable def I_r622 : List (ℕ × ℕ) := mch I_r621 29 1
private theorem R_r622 : VR F_r622 I_r622 := vr_d (vr_root V_r621.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w279 : PLift (GW 3 F_r622 31 0 I_r622 [] = true) := ⟨by decide +kernel⟩
private lemma n275 (hP : PatsOK PATS) : Ext F_r622 31 0 3 :=
  (runV hP R_r622 c_w279.down (by decide) (by decide))

private def F_r623 : List (ℕ × ℕ) := [(3, 1), (7, 8), (11, 1), (17, 2)]
private def I_r623 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r623)
private def V_r623 : PLift (RootS F_r623 F_r623 I_r623 = true) := ⟨by decide +kernel⟩
noncomputable def F_r624 : List (ℕ × ℕ) := F_r623 ++ [(23, 1)]
noncomputable def I_r624 : List (ℕ × ℕ) := mch I_r623 23 1
private theorem R_r624 : VR F_r624 I_r624 := vr_d (vr_root V_r623.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r625 : List (ℕ × ℕ) := F_r624 ++ [(29, 1)]
noncomputable def I_r625 : List (ℕ × ℕ) := mch I_r624 29 1
private theorem R_r625 : VR F_r625 I_r625 := vr_d R_r624 pq29 (by decide +kernel) (by decide) rfl
private def c_w280 : PLift (GW 3 F_r625 31 0 I_r625 [] = true) := ⟨by decide +kernel⟩
private lemma n276 (hP : PatsOK PATS) : Ext F_r625 31 0 3 :=
  (runV hP R_r625 c_w280.down (by decide) (by decide))

private def F_r626 : List (ℕ × ℕ) := [(3, 1), (7, 8), (11, 1), (17, 3)]
private def I_r626 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r626)
private def V_r626 : PLift (RootS F_r626 F_r626 I_r626 = true) := ⟨by decide +kernel⟩
noncomputable def F_r627 : List (ℕ × ℕ) := F_r626 ++ [(23, 1)]
noncomputable def I_r627 : List (ℕ × ℕ) := mch I_r626 23 1
private theorem R_r627 : VR F_r627 I_r627 := vr_d (vr_root V_r626.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r628 : List (ℕ × ℕ) := F_r627 ++ [(29, 1)]
noncomputable def I_r628 : List (ℕ × ℕ) := mch I_r627 29 1
private theorem R_r628 : VR F_r628 I_r628 := vr_d R_r627 pq29 (by decide +kernel) (by decide) rfl
private def c_w281 : PLift (GW 3 F_r628 31 0 I_r628 [] = true) := ⟨by decide +kernel⟩
private lemma n277 (hP : PatsOK PATS) : Ext F_r628 31 0 3 :=
  (runV hP R_r628 c_w281.down (by decide) (by decide))

private def F_r629 : List (ℕ × ℕ) := [(3, 1), (7, 8), (11, 1), (17, 4)]
private def I_r629 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r629)
private def V_r629 : PLift (RootS F_r629 F_r629 I_r629 = true) := ⟨by decide +kernel⟩
noncomputable def F_r630 : List (ℕ × ℕ) := F_r629 ++ [(23, 1)]
noncomputable def I_r630 : List (ℕ × ℕ) := mch I_r629 23 1
private theorem R_r630 : VR F_r630 I_r630 := vr_d (vr_root V_r629.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r631 : List (ℕ × ℕ) := F_r630 ++ [(29, 1)]
noncomputable def I_r631 : List (ℕ × ℕ) := mch I_r630 29 1
private theorem R_r631 : VR F_r631 I_r631 := vr_d R_r630 pq29 (by decide +kernel) (by decide) rfl
private def c_w282 : PLift (GW 3 F_r631 31 0 I_r631 [] = true) := ⟨by decide +kernel⟩
private lemma n278 (hP : PatsOK PATS) : Ext F_r631 31 0 3 :=
  (runV hP R_r631 c_w282.down (by decide) (by decide))

private def F_r632 : List (ℕ × ℕ) := [(3, 1), (7, 8), (11, 2), (17, 1)]
private def I_r632 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r632)
private def V_r632 : PLift (RootS F_r632 F_r632 I_r632 = true) := ⟨by decide +kernel⟩
noncomputable def F_r633 : List (ℕ × ℕ) := F_r632 ++ [(23, 1)]
noncomputable def I_r633 : List (ℕ × ℕ) := mch I_r632 23 1
private theorem R_r633 : VR F_r633 I_r633 := vr_d (vr_root V_r632.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r634 : List (ℕ × ℕ) := F_r633 ++ [(29, 1)]
noncomputable def I_r634 : List (ℕ × ℕ) := mch I_r633 29 1
private theorem R_r634 : VR F_r634 I_r634 := vr_d R_r633 pq29 (by decide +kernel) (by decide) rfl
private def c_w283 : PLift (GW 3 F_r634 31 0 I_r634 [] = true) := ⟨by decide +kernel⟩
private lemma n279 (hP : PatsOK PATS) : Ext F_r634 31 0 3 :=
  (runV hP R_r634 c_w283.down (by decide) (by decide))

private def F_r635 : List (ℕ × ℕ) := [(3, 1), (7, 8), (11, 2), (17, 2)]
private def I_r635 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r635)
private def V_r635 : PLift (RootS F_r635 F_r635 I_r635 = true) := ⟨by decide +kernel⟩
noncomputable def F_r636 : List (ℕ × ℕ) := F_r635 ++ [(23, 1)]
noncomputable def I_r636 : List (ℕ × ℕ) := mch I_r635 23 1
private theorem R_r636 : VR F_r636 I_r636 := vr_d (vr_root V_r635.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r637 : List (ℕ × ℕ) := F_r636 ++ [(29, 1)]
noncomputable def I_r637 : List (ℕ × ℕ) := mch I_r636 29 1
private theorem R_r637 : VR F_r637 I_r637 := vr_d R_r636 pq29 (by decide +kernel) (by decide) rfl
private def c_w284 : PLift (GW 3 F_r637 31 0 I_r637 [] = true) := ⟨by decide +kernel⟩
private lemma n280 (hP : PatsOK PATS) : Ext F_r637 31 0 3 :=
  (runV hP R_r637 c_w284.down (by decide) (by decide))

private def F_r638 : List (ℕ × ℕ) := [(3, 1), (7, 8), (11, 2)]
private def I_r638 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r638)
private def V_r638 : PLift (RootS F_r638 F_r638 I_r638 = true) := ⟨by decide +kernel⟩
noncomputable def F_r639 : List (ℕ × ℕ) := F_r638 ++ [(17, 3)]
noncomputable def I_r639 : List (ℕ × ℕ) := mch I_r638 17 3
private theorem R_r639 : VR F_r639 I_r639 := vr_d (vr_root V_r638.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r640 : List (ℕ × ℕ) := F_r639 ++ [(23, 1)]
noncomputable def I_r640 : List (ℕ × ℕ) := mch I_r639 23 1
private theorem R_r640 : VR F_r640 I_r640 := vr_d R_r639 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r641 : List (ℕ × ℕ) := F_r640 ++ [(29, 1)]
noncomputable def I_r641 : List (ℕ × ℕ) := mch I_r640 29 1
private theorem R_r641 : VR F_r641 I_r641 := vr_d R_r640 pq29 (by decide +kernel) (by decide) rfl
private def c_w285 : PLift (GW 3 F_r641 31 0 I_r641 [] = true) := ⟨by decide +kernel⟩
private lemma n281 (hP : PatsOK PATS) : Ext F_r641 31 0 3 :=
  (runV hP R_r641 c_w285.down (by decide) (by decide))

private def F_r642 : List (ℕ × ℕ) := [(3, 1), (7, 8), (11, 3), (17, 1)]
private def I_r642 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r642)
private def V_r642 : PLift (RootS F_r642 F_r642 I_r642 = true) := ⟨by decide +kernel⟩
noncomputable def F_r643 : List (ℕ × ℕ) := F_r642 ++ [(23, 1)]
noncomputable def I_r643 : List (ℕ × ℕ) := mch I_r642 23 1
private theorem R_r643 : VR F_r643 I_r643 := vr_d (vr_root V_r642.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r644 : List (ℕ × ℕ) := F_r643 ++ [(29, 1)]
noncomputable def I_r644 : List (ℕ × ℕ) := mch I_r643 29 1
private theorem R_r644 : VR F_r644 I_r644 := vr_d R_r643 pq29 (by decide +kernel) (by decide) rfl
private def c_w286 : PLift (GW 3 F_r644 31 0 I_r644 [] = true) := ⟨by decide +kernel⟩
private lemma n282 (hP : PatsOK PATS) : Ext F_r644 31 0 3 :=
  (runV hP R_r644 c_w286.down (by decide) (by decide))

private def F_r645 : List (ℕ × ℕ) := [(3, 1), (7, 8), (11, 3)]
private def I_r645 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r645)
private def V_r645 : PLift (RootS F_r645 F_r645 I_r645 = true) := ⟨by decide +kernel⟩
noncomputable def F_r646 : List (ℕ × ℕ) := F_r645 ++ [(17, 2)]
noncomputable def I_r646 : List (ℕ × ℕ) := mch I_r645 17 2
private theorem R_r646 : VR F_r646 I_r646 := vr_d (vr_root V_r645.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r647 : List (ℕ × ℕ) := F_r646 ++ [(23, 1)]
noncomputable def I_r647 : List (ℕ × ℕ) := mch I_r646 23 1
private theorem R_r647 : VR F_r647 I_r647 := vr_d R_r646 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r648 : List (ℕ × ℕ) := F_r647 ++ [(29, 1)]
noncomputable def I_r648 : List (ℕ × ℕ) := mch I_r647 29 1
private theorem R_r648 : VR F_r648 I_r648 := vr_d R_r647 pq29 (by decide +kernel) (by decide) rfl
private def c_w287 : PLift (GW 3 F_r648 31 0 I_r648 [] = true) := ⟨by decide +kernel⟩
private lemma n283 (hP : PatsOK PATS) : Ext F_r648 31 0 3 :=
  (runV hP R_r648 c_w287.down (by decide) (by decide))

private def F_r649 : List (ℕ × ℕ) := [(3, 1), (7, 8), (11, 4), (17, 1)]
private def I_r649 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r649)
private def V_r649 : PLift (RootS F_r649 F_r649 I_r649 = true) := ⟨by decide +kernel⟩
noncomputable def F_r650 : List (ℕ × ℕ) := F_r649 ++ [(23, 1)]
noncomputable def I_r650 : List (ℕ × ℕ) := mch I_r649 23 1
private theorem R_r650 : VR F_r650 I_r650 := vr_d (vr_root V_r649.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r651 : List (ℕ × ℕ) := F_r650 ++ [(29, 1)]
noncomputable def I_r651 : List (ℕ × ℕ) := mch I_r650 29 1
private theorem R_r651 : VR F_r651 I_r651 := vr_d R_r650 pq29 (by decide +kernel) (by decide) rfl
private def c_w288 : PLift (GW 3 F_r651 31 0 I_r651 [] = true) := ⟨by decide +kernel⟩
private lemma n284 (hP : PatsOK PATS) : Ext F_r651 31 0 3 :=
  (runV hP R_r651 c_w288.down (by decide) (by decide))

private def F_r652 : List (ℕ × ℕ) := [(3, 1), (7, 8), (11, 5)]
private def I_r652 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r652)
private def V_r652 : PLift (RootS F_r652 F_r652 I_r652 = true) := ⟨by decide +kernel⟩
noncomputable def F_r653 : List (ℕ × ℕ) := F_r652 ++ [(17, 1)]
noncomputable def I_r653 : List (ℕ × ℕ) := mch I_r652 17 1
private theorem R_r653 : VR F_r653 I_r653 := vr_d (vr_root V_r652.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r654 : List (ℕ × ℕ) := F_r653 ++ [(23, 1)]
noncomputable def I_r654 : List (ℕ × ℕ) := mch I_r653 23 1
private theorem R_r654 : VR F_r654 I_r654 := vr_d R_r653 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r655 : List (ℕ × ℕ) := F_r654 ++ [(29, 1)]
noncomputable def I_r655 : List (ℕ × ℕ) := mch I_r654 29 1
private theorem R_r655 : VR F_r655 I_r655 := vr_d R_r654 pq29 (by decide +kernel) (by decide) rfl
private def c_w289 : PLift (GW 3 F_r655 31 0 I_r655 [] = true) := ⟨by decide +kernel⟩
private lemma n285 (hP : PatsOK PATS) : Ext F_r655 31 0 3 :=
  (runV hP R_r655 c_w289.down (by decide) (by decide))

private def F_r656 : List (ℕ × ℕ) := [(3, 1), (7, 9), (11, 1), (17, 1), (23, 1)]
private def I_r656 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r656)
private def V_r656 : PLift (RootS F_r656 F_r656 I_r656 = true) := ⟨by decide +kernel⟩
noncomputable def F_r657 : List (ℕ × ℕ) := F_r656 ++ [(29, 1)]
noncomputable def I_r657 : List (ℕ × ℕ) := mch I_r656 29 1
private theorem R_r657 : VR F_r657 I_r657 := vr_d (vr_root V_r656.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w290 : PLift (GW 3 F_r657 31 0 I_r657 [] = true) := ⟨by decide +kernel⟩
private lemma n286 (hP : PatsOK PATS) : Ext F_r657 31 0 3 :=
  (runV hP R_r657 c_w290.down (by decide) (by decide))

private def F_r658 : List (ℕ × ℕ) := [(3, 1), (7, 9), (11, 1), (17, 2)]
private def I_r658 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r658)
private def V_r658 : PLift (RootS F_r658 F_r658 I_r658 = true) := ⟨by decide +kernel⟩
noncomputable def F_r659 : List (ℕ × ℕ) := F_r658 ++ [(23, 1)]
noncomputable def I_r659 : List (ℕ × ℕ) := mch I_r658 23 1
private theorem R_r659 : VR F_r659 I_r659 := vr_d (vr_root V_r658.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r660 : List (ℕ × ℕ) := F_r659 ++ [(29, 1)]
noncomputable def I_r660 : List (ℕ × ℕ) := mch I_r659 29 1
private theorem R_r660 : VR F_r660 I_r660 := vr_d R_r659 pq29 (by decide +kernel) (by decide) rfl
private def c_w291 : PLift (GW 3 F_r660 31 0 I_r660 [] = true) := ⟨by decide +kernel⟩
private lemma n287 (hP : PatsOK PATS) : Ext F_r660 31 0 3 :=
  (runV hP R_r660 c_w291.down (by decide) (by decide))

private def F_r661 : List (ℕ × ℕ) := [(3, 1), (7, 9), (11, 1), (17, 3)]
private def I_r661 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r661)
private def V_r661 : PLift (RootS F_r661 F_r661 I_r661 = true) := ⟨by decide +kernel⟩
noncomputable def F_r662 : List (ℕ × ℕ) := F_r661 ++ [(23, 1)]
noncomputable def I_r662 : List (ℕ × ℕ) := mch I_r661 23 1
private theorem R_r662 : VR F_r662 I_r662 := vr_d (vr_root V_r661.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r663 : List (ℕ × ℕ) := F_r662 ++ [(29, 1)]
noncomputable def I_r663 : List (ℕ × ℕ) := mch I_r662 29 1
private theorem R_r663 : VR F_r663 I_r663 := vr_d R_r662 pq29 (by decide +kernel) (by decide) rfl
private def c_w292 : PLift (GW 3 F_r663 31 0 I_r663 [] = true) := ⟨by decide +kernel⟩
private lemma n288 (hP : PatsOK PATS) : Ext F_r663 31 0 3 :=
  (runV hP R_r663 c_w292.down (by decide) (by decide))

private def F_r664 : List (ℕ × ℕ) := [(3, 1), (7, 9), (11, 2), (17, 1)]
private def I_r664 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r664)
private def V_r664 : PLift (RootS F_r664 F_r664 I_r664 = true) := ⟨by decide +kernel⟩
noncomputable def F_r665 : List (ℕ × ℕ) := F_r664 ++ [(23, 1)]
noncomputable def I_r665 : List (ℕ × ℕ) := mch I_r664 23 1
private theorem R_r665 : VR F_r665 I_r665 := vr_d (vr_root V_r664.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r666 : List (ℕ × ℕ) := F_r665 ++ [(29, 1)]
noncomputable def I_r666 : List (ℕ × ℕ) := mch I_r665 29 1
private theorem R_r666 : VR F_r666 I_r666 := vr_d R_r665 pq29 (by decide +kernel) (by decide) rfl
private def c_w293 : PLift (GW 3 F_r666 31 0 I_r666 [] = true) := ⟨by decide +kernel⟩
private lemma n289 (hP : PatsOK PATS) : Ext F_r666 31 0 3 :=
  (runV hP R_r666 c_w293.down (by decide) (by decide))

private def F_r667 : List (ℕ × ℕ) := [(3, 1), (7, 9), (11, 2), (17, 2)]
private def I_r667 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r667)
private def V_r667 : PLift (RootS F_r667 F_r667 I_r667 = true) := ⟨by decide +kernel⟩
noncomputable def F_r668 : List (ℕ × ℕ) := F_r667 ++ [(23, 1)]
noncomputable def I_r668 : List (ℕ × ℕ) := mch I_r667 23 1
private theorem R_r668 : VR F_r668 I_r668 := vr_d (vr_root V_r667.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r669 : List (ℕ × ℕ) := F_r668 ++ [(29, 1)]
noncomputable def I_r669 : List (ℕ × ℕ) := mch I_r668 29 1
private theorem R_r669 : VR F_r669 I_r669 := vr_d R_r668 pq29 (by decide +kernel) (by decide) rfl
private def c_w294 : PLift (GW 3 F_r669 31 0 I_r669 [] = true) := ⟨by decide +kernel⟩
private lemma n290 (hP : PatsOK PATS) : Ext F_r669 31 0 3 :=
  (runV hP R_r669 c_w294.down (by decide) (by decide))

private def F_r670 : List (ℕ × ℕ) := [(3, 1), (7, 9), (11, 3), (17, 1)]
private def I_r670 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r670)
private def V_r670 : PLift (RootS F_r670 F_r670 I_r670 = true) := ⟨by decide +kernel⟩
noncomputable def F_r671 : List (ℕ × ℕ) := F_r670 ++ [(23, 1)]
noncomputable def I_r671 : List (ℕ × ℕ) := mch I_r670 23 1
private theorem R_r671 : VR F_r671 I_r671 := vr_d (vr_root V_r670.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r672 : List (ℕ × ℕ) := F_r671 ++ [(29, 1)]
noncomputable def I_r672 : List (ℕ × ℕ) := mch I_r671 29 1
private theorem R_r672 : VR F_r672 I_r672 := vr_d R_r671 pq29 (by decide +kernel) (by decide) rfl
private def c_w295 : PLift (GW 3 F_r672 31 0 I_r672 [] = true) := ⟨by decide +kernel⟩
private lemma n291 (hP : PatsOK PATS) : Ext F_r672 31 0 3 :=
  (runV hP R_r672 c_w295.down (by decide) (by decide))

private def F_r673 : List (ℕ × ℕ) := [(3, 1), (7, 9), (11, 3)]
private def I_r673 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r673)
private def V_r673 : PLift (RootS F_r673 F_r673 I_r673 = true) := ⟨by decide +kernel⟩
noncomputable def F_r674 : List (ℕ × ℕ) := F_r673 ++ [(17, 2)]
noncomputable def I_r674 : List (ℕ × ℕ) := mch I_r673 17 2
private theorem R_r674 : VR F_r674 I_r674 := vr_d (vr_root V_r673.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r675 : List (ℕ × ℕ) := F_r674 ++ [(23, 1)]
noncomputable def I_r675 : List (ℕ × ℕ) := mch I_r674 23 1
private theorem R_r675 : VR F_r675 I_r675 := vr_d R_r674 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r676 : List (ℕ × ℕ) := F_r675 ++ [(29, 1)]
noncomputable def I_r676 : List (ℕ × ℕ) := mch I_r675 29 1
private theorem R_r676 : VR F_r676 I_r676 := vr_d R_r675 pq29 (by decide +kernel) (by decide) rfl
private def c_w296 : PLift (GW 3 F_r676 31 0 I_r676 [] = true) := ⟨by decide +kernel⟩
private lemma n292 (hP : PatsOK PATS) : Ext F_r676 31 0 3 :=
  (runV hP R_r676 c_w296.down (by decide) (by decide))

private def F_r677 : List (ℕ × ℕ) := [(3, 1), (7, 9), (11, 4)]
private def I_r677 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r677)
private def V_r677 : PLift (RootS F_r677 F_r677 I_r677 = true) := ⟨by decide +kernel⟩
noncomputable def F_r678 : List (ℕ × ℕ) := F_r677 ++ [(17, 1)]
noncomputable def I_r678 : List (ℕ × ℕ) := mch I_r677 17 1
private theorem R_r678 : VR F_r678 I_r678 := vr_d (vr_root V_r677.down) pq17 (by decide +kernel) (by decide) rfl
noncomputable def F_r679 : List (ℕ × ℕ) := F_r678 ++ [(23, 1)]
noncomputable def I_r679 : List (ℕ × ℕ) := mch I_r678 23 1
private theorem R_r679 : VR F_r679 I_r679 := vr_d R_r678 pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r680 : List (ℕ × ℕ) := F_r679 ++ [(29, 1)]
noncomputable def I_r680 : List (ℕ × ℕ) := mch I_r679 29 1
private theorem R_r680 : VR F_r680 I_r680 := vr_d R_r679 pq29 (by decide +kernel) (by decide) rfl
private def c_w297 : PLift (GW 3 F_r680 31 0 I_r680 [] = true) := ⟨by decide +kernel⟩
private lemma n293 (hP : PatsOK PATS) : Ext F_r680 31 0 3 :=
  (runV hP R_r680 c_w297.down (by decide) (by decide))

private def F_r681 : List (ℕ × ℕ) := [(3, 1), (7, 10), (11, 1), (17, 1), (23, 1)]
private def I_r681 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r681)
private def V_r681 : PLift (RootS F_r681 F_r681 I_r681 = true) := ⟨by decide +kernel⟩
noncomputable def F_r682 : List (ℕ × ℕ) := F_r681 ++ [(29, 1)]
noncomputable def I_r682 : List (ℕ × ℕ) := mch I_r681 29 1
private theorem R_r682 : VR F_r682 I_r682 := vr_d (vr_root V_r681.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w298 : PLift (GW 3 F_r682 31 0 I_r682 [] = true) := ⟨by decide +kernel⟩
private lemma n294 (hP : PatsOK PATS) : Ext F_r682 31 0 3 :=
  (runV hP R_r682 c_w298.down (by decide) (by decide))

private def F_r683 : List (ℕ × ℕ) := [(3, 1), (7, 10), (11, 1), (17, 2)]
private def I_r683 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r683)
private def V_r683 : PLift (RootS F_r683 F_r683 I_r683 = true) := ⟨by decide +kernel⟩
noncomputable def F_r684 : List (ℕ × ℕ) := F_r683 ++ [(23, 1)]
noncomputable def I_r684 : List (ℕ × ℕ) := mch I_r683 23 1
private theorem R_r684 : VR F_r684 I_r684 := vr_d (vr_root V_r683.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r685 : List (ℕ × ℕ) := F_r684 ++ [(29, 1)]
noncomputable def I_r685 : List (ℕ × ℕ) := mch I_r684 29 1
private theorem R_r685 : VR F_r685 I_r685 := vr_d R_r684 pq29 (by decide +kernel) (by decide) rfl
private def c_w299 : PLift (GW 3 F_r685 31 0 I_r685 [] = true) := ⟨by decide +kernel⟩
private lemma n295 (hP : PatsOK PATS) : Ext F_r685 31 0 3 :=
  (runV hP R_r685 c_w299.down (by decide) (by decide))

private def F_r686 : List (ℕ × ℕ) := [(3, 1), (7, 10), (11, 1), (17, 3)]
private def I_r686 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r686)
private def V_r686 : PLift (RootS F_r686 F_r686 I_r686 = true) := ⟨by decide +kernel⟩
noncomputable def F_r687 : List (ℕ × ℕ) := F_r686 ++ [(23, 1)]
noncomputable def I_r687 : List (ℕ × ℕ) := mch I_r686 23 1
private theorem R_r687 : VR F_r687 I_r687 := vr_d (vr_root V_r686.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r688 : List (ℕ × ℕ) := F_r687 ++ [(29, 1)]
noncomputable def I_r688 : List (ℕ × ℕ) := mch I_r687 29 1
private theorem R_r688 : VR F_r688 I_r688 := vr_d R_r687 pq29 (by decide +kernel) (by decide) rfl
private def c_w300 : PLift (GW 3 F_r688 31 0 I_r688 [] = true) := ⟨by decide +kernel⟩
private lemma n296 (hP : PatsOK PATS) : Ext F_r688 31 0 3 :=
  (runV hP R_r688 c_w300.down (by decide) (by decide))

private def F_r689 : List (ℕ × ℕ) := [(3, 1), (7, 10), (11, 2), (17, 1)]
private def I_r689 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r689)
private def V_r689 : PLift (RootS F_r689 F_r689 I_r689 = true) := ⟨by decide +kernel⟩
noncomputable def F_r690 : List (ℕ × ℕ) := F_r689 ++ [(23, 1)]
noncomputable def I_r690 : List (ℕ × ℕ) := mch I_r689 23 1
private theorem R_r690 : VR F_r690 I_r690 := vr_d (vr_root V_r689.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r691 : List (ℕ × ℕ) := F_r690 ++ [(29, 1)]
noncomputable def I_r691 : List (ℕ × ℕ) := mch I_r690 29 1
private theorem R_r691 : VR F_r691 I_r691 := vr_d R_r690 pq29 (by decide +kernel) (by decide) rfl
private def c_w301 : PLift (GW 3 F_r691 31 0 I_r691 [] = true) := ⟨by decide +kernel⟩
private lemma n297 (hP : PatsOK PATS) : Ext F_r691 31 0 3 :=
  (runV hP R_r691 c_w301.down (by decide) (by decide))

private def F_r692 : List (ℕ × ℕ) := [(3, 1), (7, 10), (11, 2), (17, 2)]
private def I_r692 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r692)
private def V_r692 : PLift (RootS F_r692 F_r692 I_r692 = true) := ⟨by decide +kernel⟩
noncomputable def F_r693 : List (ℕ × ℕ) := F_r692 ++ [(23, 1)]
noncomputable def I_r693 : List (ℕ × ℕ) := mch I_r692 23 1
private theorem R_r693 : VR F_r693 I_r693 := vr_d (vr_root V_r692.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r694 : List (ℕ × ℕ) := F_r693 ++ [(29, 1)]
noncomputable def I_r694 : List (ℕ × ℕ) := mch I_r693 29 1
private theorem R_r694 : VR F_r694 I_r694 := vr_d R_r693 pq29 (by decide +kernel) (by decide) rfl
private def c_w302 : PLift (GW 3 F_r694 31 0 I_r694 [] = true) := ⟨by decide +kernel⟩
private lemma n298 (hP : PatsOK PATS) : Ext F_r694 31 0 3 :=
  (runV hP R_r694 c_w302.down (by decide) (by decide))

private def F_r695 : List (ℕ × ℕ) := [(3, 1), (7, 10), (11, 3), (17, 1)]
private def I_r695 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r695)
private def V_r695 : PLift (RootS F_r695 F_r695 I_r695 = true) := ⟨by decide +kernel⟩
noncomputable def F_r696 : List (ℕ × ℕ) := F_r695 ++ [(23, 1)]
noncomputable def I_r696 : List (ℕ × ℕ) := mch I_r695 23 1
private theorem R_r696 : VR F_r696 I_r696 := vr_d (vr_root V_r695.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r697 : List (ℕ × ℕ) := F_r696 ++ [(29, 1)]
noncomputable def I_r697 : List (ℕ × ℕ) := mch I_r696 29 1
private theorem R_r697 : VR F_r697 I_r697 := vr_d R_r696 pq29 (by decide +kernel) (by decide) rfl
private def c_w303 : PLift (GW 3 F_r697 31 0 I_r697 [] = true) := ⟨by decide +kernel⟩
private lemma n299 (hP : PatsOK PATS) : Ext F_r697 31 0 3 :=
  (runV hP R_r697 c_w303.down (by decide) (by decide))

private def F_r698 : List (ℕ × ℕ) := [(3, 1), (7, 11), (11, 1), (17, 1), (23, 1)]
private def I_r698 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r698)
private def V_r698 : PLift (RootS F_r698 F_r698 I_r698 = true) := ⟨by decide +kernel⟩
noncomputable def F_r699 : List (ℕ × ℕ) := F_r698 ++ [(29, 1)]
noncomputable def I_r699 : List (ℕ × ℕ) := mch I_r698 29 1
private theorem R_r699 : VR F_r699 I_r699 := vr_d (vr_root V_r698.down) pq29 (by decide +kernel) (by decide) rfl
private def c_w304 : PLift (GW 3 F_r699 31 0 I_r699 [] = true) := ⟨by decide +kernel⟩
private lemma n300 (hP : PatsOK PATS) : Ext F_r699 31 0 3 :=
  (runV hP R_r699 c_w304.down (by decide) (by decide))

private def F_r700 : List (ℕ × ℕ) := [(3, 1), (7, 11), (11, 1), (17, 2)]
private def I_r700 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r700)
private def V_r700 : PLift (RootS F_r700 F_r700 I_r700 = true) := ⟨by decide +kernel⟩
noncomputable def F_r701 : List (ℕ × ℕ) := F_r700 ++ [(23, 1)]
noncomputable def I_r701 : List (ℕ × ℕ) := mch I_r700 23 1
private theorem R_r701 : VR F_r701 I_r701 := vr_d (vr_root V_r700.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r702 : List (ℕ × ℕ) := F_r701 ++ [(29, 1)]
noncomputable def I_r702 : List (ℕ × ℕ) := mch I_r701 29 1
private theorem R_r702 : VR F_r702 I_r702 := vr_d R_r701 pq29 (by decide +kernel) (by decide) rfl
private def c_w305 : PLift (GW 3 F_r702 31 0 I_r702 [] = true) := ⟨by decide +kernel⟩
private lemma n301 (hP : PatsOK PATS) : Ext F_r702 31 0 3 :=
  (runV hP R_r702 c_w305.down (by decide) (by decide))

private def F_r703 : List (ℕ × ℕ) := [(3, 1), (7, 11), (11, 2), (17, 1)]
private def I_r703 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r703)
private def V_r703 : PLift (RootS F_r703 F_r703 I_r703 = true) := ⟨by decide +kernel⟩
noncomputable def F_r704 : List (ℕ × ℕ) := F_r703 ++ [(23, 1)]
noncomputable def I_r704 : List (ℕ × ℕ) := mch I_r703 23 1
private theorem R_r704 : VR F_r704 I_r704 := vr_d (vr_root V_r703.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r705 : List (ℕ × ℕ) := F_r704 ++ [(29, 1)]
noncomputable def I_r705 : List (ℕ × ℕ) := mch I_r704 29 1
private theorem R_r705 : VR F_r705 I_r705 := vr_d R_r704 pq29 (by decide +kernel) (by decide) rfl
private def c_w306 : PLift (GW 3 F_r705 31 0 I_r705 [] = true) := ⟨by decide +kernel⟩
private lemma n302 (hP : PatsOK PATS) : Ext F_r705 31 0 3 :=
  (runV hP R_r705 c_w306.down (by decide) (by decide))

private def F_r706 : List (ℕ × ℕ) := [(3, 1), (7, 12), (11, 1), (17, 1)]
private def I_r706 : List (ℕ × ℕ) := subsetSumIvs (divsS F_r706)
private def V_r706 : PLift (RootS F_r706 F_r706 I_r706 = true) := ⟨by decide +kernel⟩
noncomputable def F_r707 : List (ℕ × ℕ) := F_r706 ++ [(23, 1)]
noncomputable def I_r707 : List (ℕ × ℕ) := mch I_r706 23 1
private theorem R_r707 : VR F_r707 I_r707 := vr_d (vr_root V_r706.down) pq23 (by decide +kernel) (by decide) rfl
noncomputable def F_r708 : List (ℕ × ℕ) := F_r707 ++ [(29, 1)]
noncomputable def I_r708 : List (ℕ × ℕ) := mch I_r707 29 1
private theorem R_r708 : VR F_r708 I_r708 := vr_d R_r707 pq29 (by decide +kernel) (by decide) rfl
private def c_w307 : PLift (GW 3 F_r708 31 0 I_r708 [] = true) := ⟨by decide +kernel⟩
private lemma n303 (hP : PatsOK PATS) : Ext F_r708 31 0 3 :=
  (runV hP R_r708 c_w307.down (by decide) (by decide))

private lemma link : Facts → Closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, true), (29, 1, true)] 31 3 (10 ^ 21) := by
  intro hf xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  have hP := hPats hf
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p4, e4⟩, xs5, hs4, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨p5, e5⟩, xs6, hs5, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 1 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, ha1, _⟩
  rcases hs2 with ⟨_, rfl, ha2, _⟩
  rcases hs3 with ⟨_, rfl, ha3, _⟩
  rcases hs4 with ⟨_, rfl, _, he4⟩
  obtain rfl : e4 = 1 := (he4 rfl).symm
  rcases hs5 with ⟨_, rfl, _, he5⟩
  obtain rfl : e5 = 1 := (he5 rfl).symm
  have key : Ext [(3, 1), (7, e1), (11, e2), (17, e3), (23, 1), (29, 1)] 31 0 3 := by
    rcases Nat.lt_or_ge 12 e1 with hk1 | hk1
    · exact ext_kill (l1 := [(3, 1), (7, 13), (11, 1), (17, 1), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk (by omega)) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
    interval_cases e1
    · rcases Nat.lt_or_ge 10 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (7, 1), (11, 11), (17, 1), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 9 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 1), (11, 1), (17, 10), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n7 hP
        · exact n14 hP
        · exact n15 hP
        · exact n16 hP
        · exact n17 hP
        · exact n18 hP
        · exact n19 hP
        · exact n20 hP
        · exact n21 hP
      · rcases Nat.lt_or_ge 8 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 1), (11, 2), (17, 9), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n29 hP
        · exact n36 hP
        · exact n42 hP
        · exact n43 hP
        · exact n44 hP
        · exact n45 hP
        · exact n46 hP
        · exact n47 hP
      · rcases Nat.lt_or_ge 7 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 1), (11, 3), (17, 8), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n54 hP
        · exact n60 hP
        · exact n65 hP
        · exact n66 hP
        · exact n67 hP
        · exact n68 hP
        · exact n69 hP
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 1), (11, 4), (17, 7), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n75 hP
        · exact n80 hP
        · exact n81 hP
        · exact n82 hP
        · exact n83 hP
        · exact n84 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 1), (11, 5), (17, 6), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n85 hP
        · exact n86 hP
        · exact n87 hP
        · exact n88 hP
        · exact n89 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 1), (11, 6), (17, 5), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n90 hP
        · exact n91 hP
        · exact n92 hP
        · exact n93 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 1), (11, 7), (17, 5), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n94 hP
        · exact n95 hP
        · exact n96 hP
        · exact n97 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 1), (11, 8), (17, 4), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n98 hP
        · exact n99 hP
        · exact n100 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 1), (11, 9), (17, 3), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n101 hP
        · exact n102 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 1), (11, 10), (17, 2), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n103 hP
    · rcases Nat.lt_or_ge 9 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (7, 2), (11, 10), (17, 1), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 8 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 2), (11, 1), (17, 9), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n111 hP
        · exact n112 hP
        · exact n113 hP
        · exact n114 hP
        · exact n115 hP
        · exact n116 hP
        · exact n117 hP
        · exact n118 hP
      · rcases Nat.lt_or_ge 7 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 2), (11, 2), (17, 8), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n119 hP
        · exact n120 hP
        · exact n121 hP
        · exact n122 hP
        · exact n123 hP
        · exact n124 hP
        · exact n125 hP
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 2), (11, 3), (17, 7), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n126 hP
        · exact n127 hP
        · exact n128 hP
        · exact n129 hP
        · exact n130 hP
        · exact n131 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 2), (11, 4), (17, 6), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n132 hP
        · exact n133 hP
        · exact n134 hP
        · exact n135 hP
        · exact n136 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 2), (11, 5), (17, 6), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n137 hP
        · exact n138 hP
        · exact n139 hP
        · exact n140 hP
        · exact n141 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 2), (11, 6), (17, 5), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n142 hP
        · exact n143 hP
        · exact n144 hP
        · exact n145 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 2), (11, 7), (17, 4), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n146 hP
        · exact n147 hP
        · exact n148 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 2), (11, 8), (17, 3), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n149 hP
        · exact n150 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 2), (11, 9), (17, 2), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n151 hP
    · rcases Nat.lt_or_ge 9 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (7, 3), (11, 10), (17, 1), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 7 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 3), (11, 1), (17, 8), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n152 hP
        · exact n153 hP
        · exact n154 hP
        · exact n155 hP
        · exact n156 hP
        · exact n157 hP
        · exact n158 hP
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 3), (11, 2), (17, 7), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n159 hP
        · exact n160 hP
        · exact n161 hP
        · exact n162 hP
        · exact n163 hP
        · exact n164 hP
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 3), (11, 3), (17, 7), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n165 hP
        · exact n166 hP
        · exact n167 hP
        · exact n168 hP
        · exact n169 hP
        · exact n170 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 3), (11, 4), (17, 6), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n171 hP
        · exact n172 hP
        · exact n173 hP
        · exact n174 hP
        · exact n175 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 3), (11, 5), (17, 5), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n176 hP
        · exact n177 hP
        · exact n178 hP
        · exact n179 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 3), (11, 6), (17, 4), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n180 hP
        · exact n181 hP
        · exact n182 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 3), (11, 7), (17, 3), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n183 hP
        · exact n184 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 3), (11, 8), (17, 2), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n185 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 3), (11, 9), (17, 2), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n186 hP
    · rcases Nat.lt_or_ge 8 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (7, 4), (11, 9), (17, 1), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 7 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 4), (11, 1), (17, 8), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n187 hP
        · exact n188 hP
        · exact n189 hP
        · exact n190 hP
        · exact n191 hP
        · exact n192 hP
        · exact n193 hP
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 4), (11, 2), (17, 7), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n194 hP
        · exact n195 hP
        · exact n196 hP
        · exact n197 hP
        · exact n198 hP
        · exact n199 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 4), (11, 3), (17, 6), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n200 hP
        · exact n201 hP
        · exact n202 hP
        · exact n203 hP
        · exact n204 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 4), (11, 4), (17, 5), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n205 hP
        · exact n206 hP
        · exact n207 hP
        · exact n208 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 4), (11, 5), (17, 4), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n209 hP
        · exact n210 hP
        · exact n211 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 4), (11, 6), (17, 3), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n212 hP
        · exact n213 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 4), (11, 7), (17, 3), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n214 hP
        · exact n215 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 4), (11, 8), (17, 2), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n216 hP
    · rcases Nat.lt_or_ge 7 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (7, 5), (11, 8), (17, 1), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 5), (11, 1), (17, 7), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n217 hP
        · exact n218 hP
        · exact n219 hP
        · exact n220 hP
        · exact n221 hP
        · exact n222 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 5), (11, 2), (17, 6), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n223 hP
        · exact n224 hP
        · exact n225 hP
        · exact n226 hP
        · exact n227 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 5), (11, 3), (17, 5), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n228 hP
        · exact n229 hP
        · exact n230 hP
        · exact n231 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 5), (11, 4), (17, 4), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n232 hP
        · exact n233 hP
        · exact n234 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 5), (11, 5), (17, 4), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n235 hP
        · exact n236 hP
        · exact n237 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 5), (11, 6), (17, 3), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n238 hP
        · exact n239 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 5), (11, 7), (17, 2), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n240 hP
    · rcases Nat.lt_or_ge 6 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (7, 6), (11, 7), (17, 1), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 6), (11, 1), (17, 6), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n241 hP
        · exact n242 hP
        · exact n243 hP
        · exact n244 hP
        · exact n245 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 6), (11, 2), (17, 5), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n246 hP
        · exact n247 hP
        · exact n248 hP
        · exact n249 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 6), (11, 3), (17, 5), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n250 hP
        · exact n251 hP
        · exact n252 hP
        · exact n253 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 6), (11, 4), (17, 4), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n254 hP
        · exact n255 hP
        · exact n256 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 6), (11, 5), (17, 3), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n257 hP
        · exact n258 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 6), (11, 6), (17, 2), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n259 hP
    · rcases Nat.lt_or_ge 5 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (7, 7), (11, 6), (17, 1), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 7), (11, 1), (17, 6), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n260 hP
        · exact n261 hP
        · exact n262 hP
        · exact n263 hP
        · exact n264 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 7), (11, 2), (17, 5), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n265 hP
        · exact n266 hP
        · exact n267 hP
        · exact n268 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 7), (11, 3), (17, 4), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n269 hP
        · exact n270 hP
        · exact n271 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 7), (11, 4), (17, 3), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n272 hP
        · exact n273 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 7), (11, 5), (17, 2), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n274 hP
    · rcases Nat.lt_or_ge 5 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (7, 8), (11, 6), (17, 1), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 8), (11, 1), (17, 5), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n275 hP
        · exact n276 hP
        · exact n277 hP
        · exact n278 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 8), (11, 2), (17, 4), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n279 hP
        · exact n280 hP
        · exact n281 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 8), (11, 3), (17, 3), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n282 hP
        · exact n283 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 8), (11, 4), (17, 2), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n284 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 8), (11, 5), (17, 2), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n285 hP
    · rcases Nat.lt_or_ge 4 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (7, 9), (11, 5), (17, 1), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 9), (11, 1), (17, 4), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n286 hP
        · exact n287 hP
        · exact n288 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 9), (11, 2), (17, 3), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n289 hP
        · exact n290 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 9), (11, 3), (17, 3), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n291 hP
        · exact n292 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 9), (11, 4), (17, 2), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n293 hP
    · rcases Nat.lt_or_ge 3 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (7, 10), (11, 4), (17, 1), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 10), (11, 1), (17, 4), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n294 hP
        · exact n295 hP
        · exact n296 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 10), (11, 2), (17, 3), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n297 hP
        · exact n298 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 10), (11, 3), (17, 2), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n299 hP
    · rcases Nat.lt_or_ge 2 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (7, 11), (11, 3), (17, 1), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 11), (11, 1), (17, 3), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n300 hP
        · exact n301 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 11), (11, 2), (17, 2), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n302 hP
    · rcases Nat.lt_or_ge 1 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (7, 12), (11, 2), (17, 1), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (7, 12), (11, 1), (17, 2), (23, 1), (29, 1)]) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))))) (by decide +kernel)
        interval_cases e3
        · exact n303 hP
  exact key ys (Or.inl rfl) hys hlen hpr hpw hlt hW hD

end Erdos470S191i1x1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := Erdos470S191i1x1.link

