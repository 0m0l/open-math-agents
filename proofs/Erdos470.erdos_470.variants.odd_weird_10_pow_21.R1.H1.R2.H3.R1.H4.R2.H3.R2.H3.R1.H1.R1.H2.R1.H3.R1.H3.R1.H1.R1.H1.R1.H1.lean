import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1

/-! Proof of the link Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1 (odd weird numbers below 10^21, 3 exactly once, 7 at least once, 11 exactly once, 17 exactly once, next new prime at least 31, at most 5 more primes). Kernel-checked window search with derived roots and staged root checks (worker s205, building on s191, s182 and s175). -/

namespace Erdos470S205i2x1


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


/- s205: chunked root check. The interval list is a literal, checked in stages (each stage its own kernel check). -/
private lemma ss_append : ∀ (xs ys : List ℕ),
    subsetSumIvs (xs ++ ys) = xs.foldr (fun x acc => stepIvs acc x) (subsetSumIvs ys)
  | [], _ => rfl
  | x :: xs, ys => by
    rw [List.cons_append, subsetSumIvs, ss_append xs ys, List.foldr_cons]

private lemma ss_cut {l : List ℕ} {a s : ℕ} {J1 J0 : List (ℕ × ℕ)}
    (h1 : subsetSumIvs (l.drop (a + s)) = J1)
    (h0 : ((l.drop a).take s).foldr (fun x acc => stepIvs acc x) J1 = J0) :
    subsetSumIvs (l.drop a) = J0 := by
  have e : (l.drop a).drop s = l.drop (a + s) := by rw [List.drop_drop]
  rw [← List.take_append_drop s (l.drop a), ss_append, e, h1, h0]

private def RootT (fs gs : List (ℕ × ℕ)) : Bool :=
  sdec (divsS gs) && (divsS gs).all (fun d => decide (pp fs % d = 0)) && fs.all (fun x => decide (0 < x.2)) &&
    decide (0 < pp fs)

private lemma vr_chunk {fs gs I : List (ℕ × ℕ)} (hI : subsetSumIvs ((divsS gs).drop 0) = I)
    (hR : RootT fs gs = true) : VR fs I := by
  simp only [RootT, Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨⟨⟨hdl, hdv⟩, hpos⟩, hN0⟩ := hR
  rw [List.drop_zero] at hI
  refine ⟨?_, fun x hx => by simpa using List.all_eq_true.mp hpos x hx, hN0⟩
  rw [← hI]
  refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (sdec_nodup hdl))
  intro d hd
  rw [List.mem_toFinset] at hd
  have h4 := List.all_eq_true.mp hdv d hd
  simp only [decide_eq_true_eq] at h4
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hN0.ne'⟩

private def PATS : List (List (ℕ × ℕ × Bool) × ℕ × ℕ) :=
  [([(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false)], 33, 5),
   ([(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (31, 1, false), (37, 1, false)], 43, 3)]

private def Facts : Prop :=
  Closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false)] 33 5 (10 ^ 21) ∧
  Closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (31, 1, false), (37, 1, false)] 43 3 (10 ^ 21)

private lemma hPats (hf : Facts) : PatsOK PATS := by
  intro P hP
  simp only [PATS, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl
  · exact hf.1
  · exact hf.2

def IV (fs : List (ℕ × ℕ)) : List (ℕ × ℕ) := subsetSumIvs (divsS fs)
def GW (k : ℕ) (fs : List (ℕ × ℕ)) (s u : ℕ) (ivs : List (ℕ × ℕ)) (ws : List (List ℕ)) : Bool :=
  (goW PATS k fs (pp fs) (ps fs) s u ivs ws).isSome

private lemma pq31 : Nat.Prime 31 := by norm_num
private lemma pq37 : Nat.Prime 37 := by norm_num
private lemma pq41 : Nat.Prime 41 := by norm_num
private lemma pq43 : Nat.Prime 43 := by norm_num
private def F_r0 : List (ℕ × ℕ) := [(3, 1), (7, 1), (11, 1), (17, 1)]
private def I_r0 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 8), (10, 12), (14, 15), (17, 22), (24, 25), (27, 29), (31, 66), (68, 2917), (2919, 2954), (2956, 2958), (2960, 2961), (2963, 2968), (2970, 2971), (2973, 2975), (2977, 2978), (2981, 2982), (2984, 2985), (3927, 3928), (3930, 3931), (3934, 3935), (3937, 3939), (3941, 3942), (3944, 3949), (3951, 3952), (3954, 3956), (3958, 3993), (3995, 6844), (6846, 6881), (6883, 6885), (6887, 6888), (6890, 6895), (6897, 6898), (6900, 6902), (6904, 6905), (6908, 6909), (6911, 6912)]
private def K_r0_0 : PLift (subsetSumIvs ((divsS F_r0).drop 0) = I_r0) := ⟨by decide +kernel⟩
private def W_r0 : PLift (RootT F_r0 F_r0 = true) := ⟨by decide +kernel⟩
private theorem V_r0 : VR F_r0 I_r0 := vr_chunk K_r0_0.down W_r0.down
noncomputable def F_r1 : List (ℕ × ℕ) := F_r0 ++ [(31, 1)]
noncomputable def I_r1 : List (ℕ × ℕ) := mch I_r0 31 1
private theorem R_r1 : VR F_r1 I_r1 := vr_d V_r0 pq31 (by decide +kernel) (by decide) rfl
private def c_w0 : PLift (GW 4 F_r1 33 0 I_r1 [] = true) := ⟨by decide +kernel⟩
private lemma n0 (hP : PatsOK PATS) : Ext F_r1 33 0 4 :=
  (runV hP R_r1 c_w0.down (by decide) (by decide))

noncomputable def F_r2 : List (ℕ × ℕ) := F_r0 ++ [(31, 2)]
noncomputable def I_r2 : List (ℕ × ℕ) := mch I_r0 31 2
private theorem R_r2 : VR F_r2 I_r2 := vr_d V_r0 pq31 (by decide +kernel) (by decide) rfl
private def c_w1 : PLift (GW 4 F_r2 33 0 I_r2 [] = true) := ⟨by decide +kernel⟩
private lemma n1 (hP : PatsOK PATS) : Ext F_r2 33 0 4 :=
  (runV hP R_r2 c_w1.down (by decide) (by decide))

noncomputable def F_r3 : List (ℕ × ℕ) := F_r0 ++ [(31, 3)]
noncomputable def I_r3 : List (ℕ × ℕ) := mch I_r0 31 3
private theorem R_r3 : VR F_r3 I_r3 := vr_d V_r0 pq31 (by decide +kernel) (by decide) rfl
private def c_w2 : PLift (GW 4 F_r3 33 0 I_r3 [] = true) := ⟨by decide +kernel⟩
private lemma n2 (hP : PatsOK PATS) : Ext F_r3 33 0 4 :=
  (runV hP R_r3 c_w2.down (by decide) (by decide))

noncomputable def F_r4 : List (ℕ × ℕ) := F_r0 ++ [(31, 4)]
noncomputable def I_r4 : List (ℕ × ℕ) := mch I_r0 31 4
private theorem R_r4 : VR F_r4 I_r4 := vr_d V_r0 pq31 (by decide +kernel) (by decide) rfl
private def c_w3 : PLift (GW 4 F_r4 33 0 I_r4 [] = true) := ⟨by decide +kernel⟩
private lemma n3 (hP : PatsOK PATS) : Ext F_r4 33 0 4 :=
  (runV hP R_r4 c_w3.down (by decide) (by decide))

noncomputable def F_r5 : List (ℕ × ℕ) := F_r0 ++ [(31, 5)]
noncomputable def I_r5 : List (ℕ × ℕ) := mch I_r0 31 5
private theorem R_r5 : VR F_r5 I_r5 := vr_d V_r0 pq31 (by decide +kernel) (by decide) rfl
private def c_w4 : PLift (GW 4 F_r5 33 0 I_r5 [] = true) := ⟨by decide +kernel⟩
private lemma n4 (hP : PatsOK PATS) : Ext F_r5 33 0 4 :=
  (runV hP R_r5 c_w4.down (by decide) (by decide))

noncomputable def F_r6 : List (ℕ × ℕ) := F_r0 ++ [(31, 6)]
noncomputable def I_r6 : List (ℕ × ℕ) := mch I_r0 31 6
private theorem R_r6 : VR F_r6 I_r6 := vr_d V_r0 pq31 (by decide +kernel) (by decide) rfl
private def c_w5 : PLift (GW 4 F_r6 33 0 I_r6 [] = true) := ⟨by decide +kernel⟩
private lemma n5 (hP : PatsOK PATS) : Ext F_r6 33 0 4 :=
  (runV hP R_r6 c_w5.down (by decide) (by decide))

noncomputable def F_r7 : List (ℕ × ℕ) := F_r0 ++ [(31, 7)]
noncomputable def I_r7 : List (ℕ × ℕ) := mch I_r0 31 7
private theorem R_r7 : VR F_r7 I_r7 := vr_d V_r0 pq31 (by decide +kernel) (by decide) rfl
private def c_w6 : PLift (GW 4 F_r7 33 0 I_r7 [] = true) := ⟨by decide +kernel⟩
private lemma n6 (hP : PatsOK PATS) : Ext F_r7 33 0 4 :=
  (runV hP R_r7 c_w6.down (by decide) (by decide))

private def c_w7 : PLift (GW 5 F_r0 33 0 I_r0 [] = true) := ⟨by decide +kernel⟩
private lemma n7 (hP : PatsOK PATS) : Ext F_r0 31 0 5 :=
  (ext_split (ext_peel (fs := F_r0) (p := 31) (E := 7) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r0) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n0 hP, n1 hP, n2 hP, n3 hP, n4 hP, n5 hP, n6 hP]) (by decide)) (runV hP V_r0 c_w7.down (by decide) (by decide)))

private def F_r8 : List (ℕ × ℕ) := [(3, 1), (7, 2), (11, 1), (17, 1)]
private def I_r8 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 8), (10, 12), (14, 15), (17, 22), (24, 25), (27, 29), (31, 21728), (21730, 21732), (21734, 21735), (21737, 21742), (21744, 21745), (21747, 21749), (21751, 21752), (21755, 21756), (21758, 21759), (27489, 27490), (27492, 27493), (27496, 27497), (27499, 27501), (27503, 27504), (27506, 27511), (27513, 27514), (27516, 27518), (27520, 49217), (49219, 49221), (49223, 49224), (49226, 49231), (49233, 49234), (49236, 49238), (49240, 49241), (49244, 49245), (49247, 49248)]
private def K_r8_0 : PLift (subsetSumIvs ((divsS F_r8).drop 0) = I_r8) := ⟨by decide +kernel⟩
private def W_r8 : PLift (RootT F_r8 F_r8 = true) := ⟨by decide +kernel⟩
private theorem V_r8 : VR F_r8 I_r8 := vr_chunk K_r8_0.down W_r8.down
noncomputable def F_r9 : List (ℕ × ℕ) := F_r8 ++ [(31, 1)]
noncomputable def I_r9 : List (ℕ × ℕ) := mch I_r8 31 1
private theorem R_r9 : VR F_r9 I_r9 := vr_d V_r8 pq31 (by decide +kernel) (by decide) rfl
private def c_w8 : PLift (GW 4 F_r9 33 37 I_r9 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r10 : List (ℕ × ℕ) := F_r9 ++ [(37, 1)]
noncomputable def I_r10 : List (ℕ × ℕ) := mch I_r9 37 1
private theorem R_r10 : VR F_r10 I_r10 := vr_d R_r9 pq37 (by decide +kernel) (by decide) rfl
private def c_w9 : PLift (GW 3 F_r10 39 41 I_r10 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r11 : List (ℕ × ℕ) := F_r10 ++ [(41, 1)]
noncomputable def I_r11 : List (ℕ × ℕ) := mch I_r10 41 1
private theorem R_r11 : VR F_r11 I_r11 := vr_d R_r10 pq41 (by decide +kernel) (by decide) rfl
private def c_w10 : PLift (GW 2 F_r11 43 0 I_r11 [] = true) := ⟨by decide +kernel⟩
private lemma n8 (hP : PatsOK PATS) : Ext F_r11 43 0 2 :=
  (runV hP R_r11 c_w10.down (by decide) (by decide))

noncomputable def F_r12 : List (ℕ × ℕ) := F_r10 ++ [(41, 2)]
noncomputable def I_r12 : List (ℕ × ℕ) := mch I_r10 41 2
private theorem R_r12 : VR F_r12 I_r12 := vr_d R_r10 pq41 (by decide +kernel) (by decide) rfl
private def c_w11 : PLift (GW 2 F_r12 43 0 I_r12 [] = true) := ⟨by decide +kernel⟩
private lemma n9 (hP : PatsOK PATS) : Ext F_r12 43 0 2 :=
  (runV hP R_r12 c_w11.down (by decide) (by decide))

noncomputable def F_r13 : List (ℕ × ℕ) := F_r10 ++ [(41, 3)]
noncomputable def I_r13 : List (ℕ × ℕ) := mch I_r10 41 3
private theorem R_r13 : VR F_r13 I_r13 := vr_d R_r10 pq41 (by decide +kernel) (by decide) rfl
private def c_w12 : PLift (GW 2 F_r13 43 0 I_r13 [] = true) := ⟨by decide +kernel⟩
private lemma n10 (hP : PatsOK PATS) : Ext F_r13 43 0 2 :=
  (runV hP R_r13 c_w12.down (by decide) (by decide))

noncomputable def F_r14 : List (ℕ × ℕ) := F_r10 ++ [(41, 4)]
noncomputable def I_r14 : List (ℕ × ℕ) := mch I_r10 41 4
private theorem R_r14 : VR F_r14 I_r14 := vr_d R_r10 pq41 (by decide +kernel) (by decide) rfl
private def c_w13 : PLift (GW 2 F_r14 43 0 I_r14 [] = true) := ⟨by decide +kernel⟩
private lemma n11 (hP : PatsOK PATS) : Ext F_r14 43 0 2 :=
  (runV hP R_r14 c_w13.down (by decide) (by decide))

noncomputable def F_r15 : List (ℕ × ℕ) := F_r10 ++ [(41, 5)]
noncomputable def I_r15 : List (ℕ × ℕ) := mch I_r10 41 5
private theorem R_r15 : VR F_r15 I_r15 := vr_d R_r10 pq41 (by decide +kernel) (by decide) rfl
private def c_w14 : PLift (GW 2 F_r15 43 0 I_r15 [] = true) := ⟨by decide +kernel⟩
private lemma n12 (hP : PatsOK PATS) : Ext F_r15 43 0 2 :=
  (runV hP R_r15 c_w14.down (by decide) (by decide))

noncomputable def F_r16 : List (ℕ × ℕ) := F_r10 ++ [(41, 6)]
noncomputable def I_r16 : List (ℕ × ℕ) := mch I_r10 41 6
private theorem R_r16 : VR F_r16 I_r16 := vr_d R_r10 pq41 (by decide +kernel) (by decide) rfl
private def c_w15 : PLift (GW 2 F_r16 43 0 I_r16 [] = true) := ⟨by decide +kernel⟩
private lemma n13 (hP : PatsOK PATS) : Ext F_r16 43 0 2 :=
  (runV hP R_r16 c_w15.down (by decide) (by decide))

private def c_w16 : PLift (GW 3 F_r10 43 0 I_r10 [] = true) := ⟨by decide +kernel⟩
private lemma n14 (hP : PatsOK PATS) : Ext F_r10 39 0 3 :=
  (ext_split (runV hP R_r10 c_w9.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r10) (p := 41) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r10) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n8 hP, n9 hP, n10 hP, n11 hP, n12 hP, n13 hP]) (by decide)) (runV hP R_r10 c_w16.down (by decide) (by decide))))

noncomputable def F_r17 : List (ℕ × ℕ) := F_r9 ++ [(37, 2)]
noncomputable def I_r17 : List (ℕ × ℕ) := mch I_r9 37 2
private theorem R_r17 : VR F_r17 I_r17 := vr_d R_r9 pq37 (by decide +kernel) (by decide) rfl
private def c_w17 : PLift (GW 3 F_r17 39 41 I_r17 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r18 : List (ℕ × ℕ) := F_r17 ++ [(41, 1)]
noncomputable def I_r18 : List (ℕ × ℕ) := mch I_r17 41 1
private theorem R_r18 : VR F_r18 I_r18 := vr_d R_r17 pq41 (by decide +kernel) (by decide) rfl
private def c_w18 : PLift (GW 2 F_r18 43 0 I_r18 [[2278, 1436, 1937, 1800, 76, 61, 6, 1]] = true) := ⟨by decide +kernel⟩
private lemma n15 (hP : PatsOK PATS) : Ext F_r18 43 0 2 :=
  (runV hP R_r18 c_w18.down (by decide) (by decide))

noncomputable def F_r19 : List (ℕ × ℕ) := F_r17 ++ [(41, 2)]
noncomputable def I_r19 : List (ℕ × ℕ) := mch I_r17 41 2
private theorem R_r19 : VR F_r19 I_r19 := vr_d R_r17 pq41 (by decide +kernel) (by decide) rfl
private def c_w19 : PLift (GW 2 F_r19 43 0 I_r19 [] = true) := ⟨by decide +kernel⟩
private lemma n16 (hP : PatsOK PATS) : Ext F_r19 43 0 2 :=
  (runV hP R_r19 c_w19.down (by decide) (by decide))

noncomputable def F_r20 : List (ℕ × ℕ) := F_r17 ++ [(41, 3)]
noncomputable def I_r20 : List (ℕ × ℕ) := mch I_r17 41 3
private theorem R_r20 : VR F_r20 I_r20 := vr_d R_r17 pq41 (by decide +kernel) (by decide) rfl
private def c_w20 : PLift (GW 2 F_r20 43 0 I_r20 [] = true) := ⟨by decide +kernel⟩
private lemma n17 (hP : PatsOK PATS) : Ext F_r20 43 0 2 :=
  (runV hP R_r20 c_w20.down (by decide) (by decide))

noncomputable def F_r21 : List (ℕ × ℕ) := F_r17 ++ [(41, 4)]
noncomputable def I_r21 : List (ℕ × ℕ) := mch I_r17 41 4
private theorem R_r21 : VR F_r21 I_r21 := vr_d R_r17 pq41 (by decide +kernel) (by decide) rfl
private def c_w21 : PLift (GW 2 F_r21 43 0 I_r21 [] = true) := ⟨by decide +kernel⟩
private lemma n18 (hP : PatsOK PATS) : Ext F_r21 43 0 2 :=
  (runV hP R_r21 c_w21.down (by decide) (by decide))

noncomputable def F_r22 : List (ℕ × ℕ) := F_r17 ++ [(41, 5)]
noncomputable def I_r22 : List (ℕ × ℕ) := mch I_r17 41 5
private theorem R_r22 : VR F_r22 I_r22 := vr_d R_r17 pq41 (by decide +kernel) (by decide) rfl
private def c_w22 : PLift (GW 2 F_r22 43 0 I_r22 [] = true) := ⟨by decide +kernel⟩
private lemma n19 (hP : PatsOK PATS) : Ext F_r22 43 0 2 :=
  (runV hP R_r22 c_w22.down (by decide) (by decide))

private def c_w23 : PLift (GW 3 F_r17 43 0 I_r17 [] = true) := ⟨by decide +kernel⟩
private lemma n20 (hP : PatsOK PATS) : Ext F_r17 39 0 3 :=
  (ext_split (runV hP R_r17 c_w17.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r17) (p := 41) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r17) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n15 hP, n16 hP, n17 hP, n18 hP, n19 hP]) (by decide)) (runV hP R_r17 c_w23.down (by decide) (by decide))))

noncomputable def F_r23 : List (ℕ × ℕ) := F_r9 ++ [(37, 3)]
noncomputable def I_r23 : List (ℕ × ℕ) := mch I_r9 37 3
private theorem R_r23 : VR F_r23 I_r23 := vr_d R_r9 pq37 (by decide +kernel) (by decide) rfl
private def c_w24 : PLift (GW 3 F_r23 39 0 I_r23 [] = true) := ⟨by decide +kernel⟩
private lemma n21 (hP : PatsOK PATS) : Ext F_r23 39 0 3 :=
  (runV hP R_r23 c_w24.down (by decide) (by decide))

noncomputable def F_r24 : List (ℕ × ℕ) := F_r9 ++ [(37, 4)]
noncomputable def I_r24 : List (ℕ × ℕ) := mch I_r9 37 4
private theorem R_r24 : VR F_r24 I_r24 := vr_d R_r9 pq37 (by decide +kernel) (by decide) rfl
private def c_w25 : PLift (GW 3 F_r24 39 0 I_r24 [] = true) := ⟨by decide +kernel⟩
private lemma n22 (hP : PatsOK PATS) : Ext F_r24 39 0 3 :=
  (runV hP R_r24 c_w25.down (by decide) (by decide))

noncomputable def F_r25 : List (ℕ × ℕ) := F_r9 ++ [(37, 5)]
noncomputable def I_r25 : List (ℕ × ℕ) := mch I_r9 37 5
private theorem R_r25 : VR F_r25 I_r25 := vr_d R_r9 pq37 (by decide +kernel) (by decide) rfl
private def c_w26 : PLift (GW 3 F_r25 39 0 I_r25 [] = true) := ⟨by decide +kernel⟩
private lemma n23 (hP : PatsOK PATS) : Ext F_r25 39 0 3 :=
  (runV hP R_r25 c_w26.down (by decide) (by decide))

noncomputable def F_r26 : List (ℕ × ℕ) := F_r9 ++ [(37, 6)]
noncomputable def I_r26 : List (ℕ × ℕ) := mch I_r9 37 6
private theorem R_r26 : VR F_r26 I_r26 := vr_d R_r9 pq37 (by decide +kernel) (by decide) rfl
private def c_w27 : PLift (GW 3 F_r26 39 0 I_r26 [] = true) := ⟨by decide +kernel⟩
private lemma n24 (hP : PatsOK PATS) : Ext F_r26 39 0 3 :=
  (runV hP R_r26 c_w27.down (by decide) (by decide))

private def c_w28 : PLift (GW 4 F_r9 39 41 I_r9 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r27 : List (ℕ × ℕ) := F_r9 ++ [(41, 1)]
noncomputable def I_r27 : List (ℕ × ℕ) := mch I_r9 41 1
private theorem R_r27 : VR F_r27 I_r27 := vr_d R_r9 pq41 (by decide +kernel) (by decide) rfl
private def c_w29 : PLift (GW 3 F_r27 43 47 I_r27 [] = true) := ⟨by decide +kernel⟩
private def c_w30 : PLift (GW 3 F_r27 47 0 I_r27 [] = true) := ⟨by decide +kernel⟩
private lemma n25 (hP : PatsOK PATS) : Ext F_r27 43 0 3 :=
  (ext_split (runV hP R_r27 c_w29.down (by decide) (by decide)) (runV hP R_r27 c_w30.down (by decide) (by decide)))

noncomputable def F_r28 : List (ℕ × ℕ) := F_r9 ++ [(41, 2)]
noncomputable def I_r28 : List (ℕ × ℕ) := mch I_r9 41 2
private theorem R_r28 : VR F_r28 I_r28 := vr_d R_r9 pq41 (by decide +kernel) (by decide) rfl
private def c_w31 : PLift (GW 3 F_r28 43 0 I_r28 [] = true) := ⟨by decide +kernel⟩
private lemma n26 (hP : PatsOK PATS) : Ext F_r28 43 0 3 :=
  (runV hP R_r28 c_w31.down (by decide) (by decide))

noncomputable def F_r29 : List (ℕ × ℕ) := F_r9 ++ [(41, 3)]
noncomputable def I_r29 : List (ℕ × ℕ) := mch I_r9 41 3
private theorem R_r29 : VR F_r29 I_r29 := vr_d R_r9 pq41 (by decide +kernel) (by decide) rfl
private def c_w32 : PLift (GW 3 F_r29 43 0 I_r29 [] = true) := ⟨by decide +kernel⟩
private lemma n27 (hP : PatsOK PATS) : Ext F_r29 43 0 3 :=
  (runV hP R_r29 c_w32.down (by decide) (by decide))

noncomputable def F_r30 : List (ℕ × ℕ) := F_r9 ++ [(41, 4)]
noncomputable def I_r30 : List (ℕ × ℕ) := mch I_r9 41 4
private theorem R_r30 : VR F_r30 I_r30 := vr_d R_r9 pq41 (by decide +kernel) (by decide) rfl
private def c_w33 : PLift (GW 3 F_r30 43 0 I_r30 [] = true) := ⟨by decide +kernel⟩
private lemma n28 (hP : PatsOK PATS) : Ext F_r30 43 0 3 :=
  (runV hP R_r30 c_w33.down (by decide) (by decide))

noncomputable def F_r31 : List (ℕ × ℕ) := F_r9 ++ [(41, 5)]
noncomputable def I_r31 : List (ℕ × ℕ) := mch I_r9 41 5
private theorem R_r31 : VR F_r31 I_r31 := vr_d R_r9 pq41 (by decide +kernel) (by decide) rfl
private def c_w34 : PLift (GW 3 F_r31 43 0 I_r31 [] = true) := ⟨by decide +kernel⟩
private lemma n29 (hP : PatsOK PATS) : Ext F_r31 43 0 3 :=
  (runV hP R_r31 c_w34.down (by decide) (by decide))

noncomputable def F_r32 : List (ℕ × ℕ) := F_r9 ++ [(41, 6)]
noncomputable def I_r32 : List (ℕ × ℕ) := mch I_r9 41 6
private theorem R_r32 : VR F_r32 I_r32 := vr_d R_r9 pq41 (by decide +kernel) (by decide) rfl
private def c_w35 : PLift (GW 3 F_r32 43 0 I_r32 [] = true) := ⟨by decide +kernel⟩
private lemma n30 (hP : PatsOK PATS) : Ext F_r32 43 0 3 :=
  (runV hP R_r32 c_w35.down (by decide) (by decide))

noncomputable def F_r33 : List (ℕ × ℕ) := F_r9 ++ [(43, 1)]
noncomputable def I_r33 : List (ℕ × ℕ) := mch I_r9 43 1
private theorem R_r33 : VR F_r33 I_r33 := vr_d R_r9 pq43 (by decide +kernel) (by decide) rfl
private def c_w36 : PLift (GW 3 F_r33 45 0 I_r33 [] = true) := ⟨by decide +kernel⟩
private lemma n31 (hP : PatsOK PATS) : Ext F_r33 45 0 3 :=
  (runV hP R_r33 c_w36.down (by decide) (by decide))

noncomputable def F_r34 : List (ℕ × ℕ) := F_r9 ++ [(43, 2)]
noncomputable def I_r34 : List (ℕ × ℕ) := mch I_r9 43 2
private theorem R_r34 : VR F_r34 I_r34 := vr_d R_r9 pq43 (by decide +kernel) (by decide) rfl
private def c_w37 : PLift (GW 3 F_r34 45 0 I_r34 [] = true) := ⟨by decide +kernel⟩
private lemma n32 (hP : PatsOK PATS) : Ext F_r34 45 0 3 :=
  (runV hP R_r34 c_w37.down (by decide) (by decide))

noncomputable def F_r35 : List (ℕ × ℕ) := F_r9 ++ [(43, 3)]
noncomputable def I_r35 : List (ℕ × ℕ) := mch I_r9 43 3
private theorem R_r35 : VR F_r35 I_r35 := vr_d R_r9 pq43 (by decide +kernel) (by decide) rfl
private def c_w38 : PLift (GW 3 F_r35 45 0 I_r35 [] = true) := ⟨by decide +kernel⟩
private lemma n33 (hP : PatsOK PATS) : Ext F_r35 45 0 3 :=
  (runV hP R_r35 c_w38.down (by decide) (by decide))

noncomputable def F_r36 : List (ℕ × ℕ) := F_r9 ++ [(43, 4)]
noncomputable def I_r36 : List (ℕ × ℕ) := mch I_r9 43 4
private theorem R_r36 : VR F_r36 I_r36 := vr_d R_r9 pq43 (by decide +kernel) (by decide) rfl
private def c_w39 : PLift (GW 3 F_r36 45 0 I_r36 [] = true) := ⟨by decide +kernel⟩
private lemma n34 (hP : PatsOK PATS) : Ext F_r36 45 0 3 :=
  (runV hP R_r36 c_w39.down (by decide) (by decide))

noncomputable def F_r37 : List (ℕ × ℕ) := F_r9 ++ [(43, 5)]
noncomputable def I_r37 : List (ℕ × ℕ) := mch I_r9 43 5
private theorem R_r37 : VR F_r37 I_r37 := vr_d R_r9 pq43 (by decide +kernel) (by decide) rfl
private def c_w40 : PLift (GW 3 F_r37 45 0 I_r37 [] = true) := ⟨by decide +kernel⟩
private lemma n35 (hP : PatsOK PATS) : Ext F_r37 45 0 3 :=
  (runV hP R_r37 c_w40.down (by decide) (by decide))

noncomputable def F_r38 : List (ℕ × ℕ) := F_r9 ++ [(43, 6)]
noncomputable def I_r38 : List (ℕ × ℕ) := mch I_r9 43 6
private theorem R_r38 : VR F_r38 I_r38 := vr_d R_r9 pq43 (by decide +kernel) (by decide) rfl
private def c_w41 : PLift (GW 3 F_r38 45 0 I_r38 [] = true) := ⟨by decide +kernel⟩
private lemma n36 (hP : PatsOK PATS) : Ext F_r38 45 0 3 :=
  (runV hP R_r38 c_w41.down (by decide) (by decide))

private def c_w42 : PLift (GW 4 F_r9 45 0 I_r9 [] = true) := ⟨by decide +kernel⟩
private lemma n37 (hP : PatsOK PATS) : Ext F_r9 33 0 4 :=
  (ext_split (ext_split (runV hP R_r9 c_w8.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r9) (p := 37) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r9) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n14 hP, n20 hP, n21 hP, n22 hP, n23 hP, n24 hP]) (by decide)) (runV hP R_r9 c_w28.down (by decide) (by decide)))) (ext_split (ext_peel (fs := F_r9) (p := 41) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r9) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n25 hP, n26 hP, n27 hP, n28 hP, n29 hP, n30 hP]) (by decide)) (ext_split (ext_peel (fs := F_r9) (p := 43) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r9) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n31 hP, n32 hP, n33 hP, n34 hP, n35 hP, n36 hP]) (by decide)) (runV hP R_r9 c_w42.down (by decide) (by decide)))))

noncomputable def F_r39 : List (ℕ × ℕ) := F_r8 ++ [(31, 2)]
noncomputable def I_r39 : List (ℕ × ℕ) := mch I_r8 31 2
private theorem R_r39 : VR F_r39 I_r39 := vr_d V_r8 pq31 (by decide +kernel) (by decide) rfl
private def c_w43 : PLift (GW 4 F_r39 33 37 I_r39 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r40 : List (ℕ × ℕ) := F_r39 ++ [(37, 1)]
noncomputable def I_r40 : List (ℕ × ℕ) := mch I_r39 37 1
private theorem R_r40 : VR F_r40 I_r40 := vr_d R_r39 pq37 (by decide +kernel) (by decide) rfl
private def c_w44 : PLift (GW 3 F_r40 39 41 I_r40 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r41 : List (ℕ × ℕ) := F_r40 ++ [(41, 1)]
noncomputable def I_r41 : List (ℕ × ℕ) := mch I_r40 41 1
private theorem R_r41 : VR F_r41 I_r41 := vr_d R_r40 pq41 (by decide +kernel) (by decide) rfl
private def c_w45 : PLift (GW 2 F_r41 43 0 I_r41 [] = true) := ⟨by decide +kernel⟩
private lemma n38 (hP : PatsOK PATS) : Ext F_r41 43 0 2 :=
  (runV hP R_r41 c_w45.down (by decide) (by decide))

noncomputable def F_r42 : List (ℕ × ℕ) := F_r40 ++ [(41, 2)]
noncomputable def I_r42 : List (ℕ × ℕ) := mch I_r40 41 2
private theorem R_r42 : VR F_r42 I_r42 := vr_d R_r40 pq41 (by decide +kernel) (by decide) rfl
private def c_w46 : PLift (GW 2 F_r42 43 0 I_r42 [] = true) := ⟨by decide +kernel⟩
private lemma n39 (hP : PatsOK PATS) : Ext F_r42 43 0 2 :=
  (runV hP R_r42 c_w46.down (by decide) (by decide))

noncomputable def F_r43 : List (ℕ × ℕ) := F_r40 ++ [(41, 3)]
noncomputable def I_r43 : List (ℕ × ℕ) := mch I_r40 41 3
private theorem R_r43 : VR F_r43 I_r43 := vr_d R_r40 pq41 (by decide +kernel) (by decide) rfl
private def c_w47 : PLift (GW 2 F_r43 43 0 I_r43 [] = true) := ⟨by decide +kernel⟩
private lemma n40 (hP : PatsOK PATS) : Ext F_r43 43 0 2 :=
  (runV hP R_r43 c_w47.down (by decide) (by decide))

noncomputable def F_r44 : List (ℕ × ℕ) := F_r40 ++ [(41, 4)]
noncomputable def I_r44 : List (ℕ × ℕ) := mch I_r40 41 4
private theorem R_r44 : VR F_r44 I_r44 := vr_d R_r40 pq41 (by decide +kernel) (by decide) rfl
private def c_w48 : PLift (GW 2 F_r44 43 0 I_r44 [] = true) := ⟨by decide +kernel⟩
private lemma n41 (hP : PatsOK PATS) : Ext F_r44 43 0 2 :=
  (runV hP R_r44 c_w48.down (by decide) (by decide))

noncomputable def F_r45 : List (ℕ × ℕ) := F_r40 ++ [(41, 5)]
noncomputable def I_r45 : List (ℕ × ℕ) := mch I_r40 41 5
private theorem R_r45 : VR F_r45 I_r45 := vr_d R_r40 pq41 (by decide +kernel) (by decide) rfl
private def c_w49 : PLift (GW 2 F_r45 43 0 I_r45 [] = true) := ⟨by decide +kernel⟩
private lemma n42 (hP : PatsOK PATS) : Ext F_r45 43 0 2 :=
  (runV hP R_r45 c_w49.down (by decide) (by decide))

private def c_w50 : PLift (GW 3 F_r40 43 0 I_r40 [] = true) := ⟨by decide +kernel⟩
private lemma n43 (hP : PatsOK PATS) : Ext F_r40 39 0 3 :=
  (ext_split (runV hP R_r40 c_w44.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r40) (p := 41) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r40) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n38 hP, n39 hP, n40 hP, n41 hP, n42 hP]) (by decide)) (runV hP R_r40 c_w50.down (by decide) (by decide))))

noncomputable def F_r46 : List (ℕ × ℕ) := F_r39 ++ [(37, 2)]
noncomputable def I_r46 : List (ℕ × ℕ) := mch I_r39 37 2
private theorem R_r46 : VR F_r46 I_r46 := vr_d R_r39 pq37 (by decide +kernel) (by decide) rfl
private def c_w51 : PLift (GW 3 F_r46 39 0 I_r46 [] = true) := ⟨by decide +kernel⟩
private lemma n44 (hP : PatsOK PATS) : Ext F_r46 39 0 3 :=
  (runV hP R_r46 c_w51.down (by decide) (by decide))

noncomputable def F_r47 : List (ℕ × ℕ) := F_r39 ++ [(37, 3)]
noncomputable def I_r47 : List (ℕ × ℕ) := mch I_r39 37 3
private theorem R_r47 : VR F_r47 I_r47 := vr_d R_r39 pq37 (by decide +kernel) (by decide) rfl
private def c_w52 : PLift (GW 3 F_r47 39 0 I_r47 [] = true) := ⟨by decide +kernel⟩
private lemma n45 (hP : PatsOK PATS) : Ext F_r47 39 0 3 :=
  (runV hP R_r47 c_w52.down (by decide) (by decide))

noncomputable def F_r48 : List (ℕ × ℕ) := F_r39 ++ [(37, 4)]
noncomputable def I_r48 : List (ℕ × ℕ) := mch I_r39 37 4
private theorem R_r48 : VR F_r48 I_r48 := vr_d R_r39 pq37 (by decide +kernel) (by decide) rfl
private def c_w53 : PLift (GW 3 F_r48 39 0 I_r48 [] = true) := ⟨by decide +kernel⟩
private lemma n46 (hP : PatsOK PATS) : Ext F_r48 39 0 3 :=
  (runV hP R_r48 c_w53.down (by decide) (by decide))

noncomputable def F_r49 : List (ℕ × ℕ) := F_r39 ++ [(37, 5)]
noncomputable def I_r49 : List (ℕ × ℕ) := mch I_r39 37 5
private theorem R_r49 : VR F_r49 I_r49 := vr_d R_r39 pq37 (by decide +kernel) (by decide) rfl
private def c_w54 : PLift (GW 3 F_r49 39 0 I_r49 [] = true) := ⟨by decide +kernel⟩
private lemma n47 (hP : PatsOK PATS) : Ext F_r49 39 0 3 :=
  (runV hP R_r49 c_w54.down (by decide) (by decide))

private def c_w55 : PLift (GW 4 F_r39 39 41 I_r39 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r50 : List (ℕ × ℕ) := F_r39 ++ [(41, 1)]
noncomputable def I_r50 : List (ℕ × ℕ) := mch I_r39 41 1
private theorem R_r50 : VR F_r50 I_r50 := vr_d R_r39 pq41 (by decide +kernel) (by decide) rfl
private def c_w56 : PLift (GW 3 F_r50 43 47 I_r50 [] = true) := ⟨by decide +kernel⟩
private def c_w57 : PLift (GW 3 F_r50 47 0 I_r50 [] = true) := ⟨by decide +kernel⟩
private lemma n48 (hP : PatsOK PATS) : Ext F_r50 43 0 3 :=
  (ext_split (runV hP R_r50 c_w56.down (by decide) (by decide)) (runV hP R_r50 c_w57.down (by decide) (by decide)))

noncomputable def F_r51 : List (ℕ × ℕ) := F_r39 ++ [(41, 2)]
noncomputable def I_r51 : List (ℕ × ℕ) := mch I_r39 41 2
private theorem R_r51 : VR F_r51 I_r51 := vr_d R_r39 pq41 (by decide +kernel) (by decide) rfl
private def c_w58 : PLift (GW 3 F_r51 43 0 I_r51 [] = true) := ⟨by decide +kernel⟩
private lemma n49 (hP : PatsOK PATS) : Ext F_r51 43 0 3 :=
  (runV hP R_r51 c_w58.down (by decide) (by decide))

noncomputable def F_r52 : List (ℕ × ℕ) := F_r39 ++ [(41, 3)]
noncomputable def I_r52 : List (ℕ × ℕ) := mch I_r39 41 3
private theorem R_r52 : VR F_r52 I_r52 := vr_d R_r39 pq41 (by decide +kernel) (by decide) rfl
private def c_w59 : PLift (GW 3 F_r52 43 0 I_r52 [] = true) := ⟨by decide +kernel⟩
private lemma n50 (hP : PatsOK PATS) : Ext F_r52 43 0 3 :=
  (runV hP R_r52 c_w59.down (by decide) (by decide))

noncomputable def F_r53 : List (ℕ × ℕ) := F_r39 ++ [(41, 4)]
noncomputable def I_r53 : List (ℕ × ℕ) := mch I_r39 41 4
private theorem R_r53 : VR F_r53 I_r53 := vr_d R_r39 pq41 (by decide +kernel) (by decide) rfl
private def c_w60 : PLift (GW 3 F_r53 43 0 I_r53 [] = true) := ⟨by decide +kernel⟩
private lemma n51 (hP : PatsOK PATS) : Ext F_r53 43 0 3 :=
  (runV hP R_r53 c_w60.down (by decide) (by decide))

noncomputable def F_r54 : List (ℕ × ℕ) := F_r39 ++ [(41, 5)]
noncomputable def I_r54 : List (ℕ × ℕ) := mch I_r39 41 5
private theorem R_r54 : VR F_r54 I_r54 := vr_d R_r39 pq41 (by decide +kernel) (by decide) rfl
private def c_w61 : PLift (GW 3 F_r54 43 0 I_r54 [] = true) := ⟨by decide +kernel⟩
private lemma n52 (hP : PatsOK PATS) : Ext F_r54 43 0 3 :=
  (runV hP R_r54 c_w61.down (by decide) (by decide))

noncomputable def F_r55 : List (ℕ × ℕ) := F_r39 ++ [(43, 1)]
noncomputable def I_r55 : List (ℕ × ℕ) := mch I_r39 43 1
private theorem R_r55 : VR F_r55 I_r55 := vr_d R_r39 pq43 (by decide +kernel) (by decide) rfl
private def c_w62 : PLift (GW 3 F_r55 45 0 I_r55 [] = true) := ⟨by decide +kernel⟩
private lemma n53 (hP : PatsOK PATS) : Ext F_r55 45 0 3 :=
  (runV hP R_r55 c_w62.down (by decide) (by decide))

noncomputable def F_r56 : List (ℕ × ℕ) := F_r39 ++ [(43, 2)]
noncomputable def I_r56 : List (ℕ × ℕ) := mch I_r39 43 2
private theorem R_r56 : VR F_r56 I_r56 := vr_d R_r39 pq43 (by decide +kernel) (by decide) rfl
private def c_w63 : PLift (GW 3 F_r56 45 0 I_r56 [] = true) := ⟨by decide +kernel⟩
private lemma n54 (hP : PatsOK PATS) : Ext F_r56 45 0 3 :=
  (runV hP R_r56 c_w63.down (by decide) (by decide))

noncomputable def F_r57 : List (ℕ × ℕ) := F_r39 ++ [(43, 3)]
noncomputable def I_r57 : List (ℕ × ℕ) := mch I_r39 43 3
private theorem R_r57 : VR F_r57 I_r57 := vr_d R_r39 pq43 (by decide +kernel) (by decide) rfl
private def c_w64 : PLift (GW 3 F_r57 45 0 I_r57 [] = true) := ⟨by decide +kernel⟩
private lemma n55 (hP : PatsOK PATS) : Ext F_r57 45 0 3 :=
  (runV hP R_r57 c_w64.down (by decide) (by decide))

noncomputable def F_r58 : List (ℕ × ℕ) := F_r39 ++ [(43, 4)]
noncomputable def I_r58 : List (ℕ × ℕ) := mch I_r39 43 4
private theorem R_r58 : VR F_r58 I_r58 := vr_d R_r39 pq43 (by decide +kernel) (by decide) rfl
private def c_w65 : PLift (GW 3 F_r58 45 0 I_r58 [] = true) := ⟨by decide +kernel⟩
private lemma n56 (hP : PatsOK PATS) : Ext F_r58 45 0 3 :=
  (runV hP R_r58 c_w65.down (by decide) (by decide))

noncomputable def F_r59 : List (ℕ × ℕ) := F_r39 ++ [(43, 5)]
noncomputable def I_r59 : List (ℕ × ℕ) := mch I_r39 43 5
private theorem R_r59 : VR F_r59 I_r59 := vr_d R_r39 pq43 (by decide +kernel) (by decide) rfl
private def c_w66 : PLift (GW 3 F_r59 45 0 I_r59 [] = true) := ⟨by decide +kernel⟩
private lemma n57 (hP : PatsOK PATS) : Ext F_r59 45 0 3 :=
  (runV hP R_r59 c_w66.down (by decide) (by decide))

private def c_w67 : PLift (GW 4 F_r39 45 0 I_r39 [] = true) := ⟨by decide +kernel⟩
private lemma n58 (hP : PatsOK PATS) : Ext F_r39 33 0 4 :=
  (ext_split (ext_split (runV hP R_r39 c_w43.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r39) (p := 37) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r39) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n43 hP, n44 hP, n45 hP, n46 hP, n47 hP]) (by decide)) (runV hP R_r39 c_w55.down (by decide) (by decide)))) (ext_split (ext_peel (fs := F_r39) (p := 41) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r39) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n48 hP, n49 hP, n50 hP, n51 hP, n52 hP]) (by decide)) (ext_split (ext_peel (fs := F_r39) (p := 43) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r39) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n53 hP, n54 hP, n55 hP, n56 hP, n57 hP]) (by decide)) (runV hP R_r39 c_w67.down (by decide) (by decide)))))

noncomputable def F_r60 : List (ℕ × ℕ) := F_r8 ++ [(31, 3)]
noncomputable def I_r60 : List (ℕ × ℕ) := mch I_r8 31 3
private theorem R_r60 : VR F_r60 I_r60 := vr_d V_r8 pq31 (by decide +kernel) (by decide) rfl
private def c_w68 : PLift (GW 4 F_r60 33 37 I_r60 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r61 : List (ℕ × ℕ) := F_r60 ++ [(37, 1)]
noncomputable def I_r61 : List (ℕ × ℕ) := mch I_r60 37 1
private theorem R_r61 : VR F_r61 I_r61 := vr_d R_r60 pq37 (by decide +kernel) (by decide) rfl
private def c_w69 : PLift (GW 3 F_r61 39 0 I_r61 [] = true) := ⟨by decide +kernel⟩
private lemma n59 (hP : PatsOK PATS) : Ext F_r61 39 0 3 :=
  (runV hP R_r61 c_w69.down (by decide) (by decide))

noncomputable def F_r62 : List (ℕ × ℕ) := F_r60 ++ [(37, 2)]
noncomputable def I_r62 : List (ℕ × ℕ) := mch I_r60 37 2
private theorem R_r62 : VR F_r62 I_r62 := vr_d R_r60 pq37 (by decide +kernel) (by decide) rfl
private def c_w70 : PLift (GW 3 F_r62 39 0 I_r62 [] = true) := ⟨by decide +kernel⟩
private lemma n60 (hP : PatsOK PATS) : Ext F_r62 39 0 3 :=
  (runV hP R_r62 c_w70.down (by decide) (by decide))

noncomputable def F_r63 : List (ℕ × ℕ) := F_r60 ++ [(37, 3)]
noncomputable def I_r63 : List (ℕ × ℕ) := mch I_r60 37 3
private theorem R_r63 : VR F_r63 I_r63 := vr_d R_r60 pq37 (by decide +kernel) (by decide) rfl
private def c_w71 : PLift (GW 3 F_r63 39 0 I_r63 [] = true) := ⟨by decide +kernel⟩
private lemma n61 (hP : PatsOK PATS) : Ext F_r63 39 0 3 :=
  (runV hP R_r63 c_w71.down (by decide) (by decide))

noncomputable def F_r64 : List (ℕ × ℕ) := F_r60 ++ [(37, 4)]
noncomputable def I_r64 : List (ℕ × ℕ) := mch I_r60 37 4
private theorem R_r64 : VR F_r64 I_r64 := vr_d R_r60 pq37 (by decide +kernel) (by decide) rfl
private def c_w72 : PLift (GW 3 F_r64 39 0 I_r64 [] = true) := ⟨by decide +kernel⟩
private lemma n62 (hP : PatsOK PATS) : Ext F_r64 39 0 3 :=
  (runV hP R_r64 c_w72.down (by decide) (by decide))

private def c_w73 : PLift (GW 4 F_r60 39 41 I_r60 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r65 : List (ℕ × ℕ) := F_r60 ++ [(41, 1)]
noncomputable def I_r65 : List (ℕ × ℕ) := mch I_r60 41 1
private theorem R_r65 : VR F_r65 I_r65 := vr_d R_r60 pq41 (by decide +kernel) (by decide) rfl
private def c_w74 : PLift (GW 3 F_r65 43 0 I_r65 [] = true) := ⟨by decide +kernel⟩
private lemma n63 (hP : PatsOK PATS) : Ext F_r65 43 0 3 :=
  (runV hP R_r65 c_w74.down (by decide) (by decide))

noncomputable def F_r66 : List (ℕ × ℕ) := F_r60 ++ [(41, 2)]
noncomputable def I_r66 : List (ℕ × ℕ) := mch I_r60 41 2
private theorem R_r66 : VR F_r66 I_r66 := vr_d R_r60 pq41 (by decide +kernel) (by decide) rfl
private def c_w75 : PLift (GW 3 F_r66 43 0 I_r66 [] = true) := ⟨by decide +kernel⟩
private lemma n64 (hP : PatsOK PATS) : Ext F_r66 43 0 3 :=
  (runV hP R_r66 c_w75.down (by decide) (by decide))

noncomputable def F_r67 : List (ℕ × ℕ) := F_r60 ++ [(41, 3)]
noncomputable def I_r67 : List (ℕ × ℕ) := mch I_r60 41 3
private theorem R_r67 : VR F_r67 I_r67 := vr_d R_r60 pq41 (by decide +kernel) (by decide) rfl
private def c_w76 : PLift (GW 3 F_r67 43 0 I_r67 [] = true) := ⟨by decide +kernel⟩
private lemma n65 (hP : PatsOK PATS) : Ext F_r67 43 0 3 :=
  (runV hP R_r67 c_w76.down (by decide) (by decide))

noncomputable def F_r68 : List (ℕ × ℕ) := F_r60 ++ [(41, 4)]
noncomputable def I_r68 : List (ℕ × ℕ) := mch I_r60 41 4
private theorem R_r68 : VR F_r68 I_r68 := vr_d R_r60 pq41 (by decide +kernel) (by decide) rfl
private def c_w77 : PLift (GW 3 F_r68 43 0 I_r68 [] = true) := ⟨by decide +kernel⟩
private lemma n66 (hP : PatsOK PATS) : Ext F_r68 43 0 3 :=
  (runV hP R_r68 c_w77.down (by decide) (by decide))

private def c_w78 : PLift (GW 4 F_r60 43 0 I_r60 [] = true) := ⟨by decide +kernel⟩
private lemma n67 (hP : PatsOK PATS) : Ext F_r60 33 0 4 :=
  (ext_split (ext_split (runV hP R_r60 c_w68.down (by decide) (by decide)) (ext_peel (fs := F_r60) (p := 37) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r60) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n59 hP, n60 hP, n61 hP, n62 hP]) (by decide))) (ext_split (runV hP R_r60 c_w73.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r60) (p := 41) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r60) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n63 hP, n64 hP, n65 hP, n66 hP]) (by decide)) (runV hP R_r60 c_w78.down (by decide) (by decide)))))

noncomputable def F_r69 : List (ℕ × ℕ) := F_r8 ++ [(31, 4)]
noncomputable def I_r69 : List (ℕ × ℕ) := mch I_r8 31 4
private theorem R_r69 : VR F_r69 I_r69 := vr_d V_r8 pq31 (by decide +kernel) (by decide) rfl
private def c_w79 : PLift (GW 4 F_r69 33 37 I_r69 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r70 : List (ℕ × ℕ) := F_r69 ++ [(37, 1)]
noncomputable def I_r70 : List (ℕ × ℕ) := mch I_r69 37 1
private theorem R_r70 : VR F_r70 I_r70 := vr_d R_r69 pq37 (by decide +kernel) (by decide) rfl
private def c_w80 : PLift (GW 3 F_r70 39 0 I_r70 [] = true) := ⟨by decide +kernel⟩
private lemma n68 (hP : PatsOK PATS) : Ext F_r70 39 0 3 :=
  (runV hP R_r70 c_w80.down (by decide) (by decide))

noncomputable def F_r71 : List (ℕ × ℕ) := F_r69 ++ [(37, 2)]
noncomputable def I_r71 : List (ℕ × ℕ) := mch I_r69 37 2
private theorem R_r71 : VR F_r71 I_r71 := vr_d R_r69 pq37 (by decide +kernel) (by decide) rfl
private def c_w81 : PLift (GW 3 F_r71 39 0 I_r71 [] = true) := ⟨by decide +kernel⟩
private lemma n69 (hP : PatsOK PATS) : Ext F_r71 39 0 3 :=
  (runV hP R_r71 c_w81.down (by decide) (by decide))

noncomputable def F_r72 : List (ℕ × ℕ) := F_r69 ++ [(37, 3)]
noncomputable def I_r72 : List (ℕ × ℕ) := mch I_r69 37 3
private theorem R_r72 : VR F_r72 I_r72 := vr_d R_r69 pq37 (by decide +kernel) (by decide) rfl
private def c_w82 : PLift (GW 3 F_r72 39 0 I_r72 [] = true) := ⟨by decide +kernel⟩
private lemma n70 (hP : PatsOK PATS) : Ext F_r72 39 0 3 :=
  (runV hP R_r72 c_w82.down (by decide) (by decide))

private def c_w83 : PLift (GW 4 F_r69 39 41 I_r69 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r73 : List (ℕ × ℕ) := F_r69 ++ [(41, 1)]
noncomputable def I_r73 : List (ℕ × ℕ) := mch I_r69 41 1
private theorem R_r73 : VR F_r73 I_r73 := vr_d R_r69 pq41 (by decide +kernel) (by decide) rfl
private def c_w84 : PLift (GW 3 F_r73 43 0 I_r73 [] = true) := ⟨by decide +kernel⟩
private lemma n71 (hP : PatsOK PATS) : Ext F_r73 43 0 3 :=
  (runV hP R_r73 c_w84.down (by decide) (by decide))

noncomputable def F_r74 : List (ℕ × ℕ) := F_r69 ++ [(41, 2)]
noncomputable def I_r74 : List (ℕ × ℕ) := mch I_r69 41 2
private theorem R_r74 : VR F_r74 I_r74 := vr_d R_r69 pq41 (by decide +kernel) (by decide) rfl
private def c_w85 : PLift (GW 3 F_r74 43 0 I_r74 [] = true) := ⟨by decide +kernel⟩
private lemma n72 (hP : PatsOK PATS) : Ext F_r74 43 0 3 :=
  (runV hP R_r74 c_w85.down (by decide) (by decide))

noncomputable def F_r75 : List (ℕ × ℕ) := F_r69 ++ [(41, 3)]
noncomputable def I_r75 : List (ℕ × ℕ) := mch I_r69 41 3
private theorem R_r75 : VR F_r75 I_r75 := vr_d R_r69 pq41 (by decide +kernel) (by decide) rfl
private def c_w86 : PLift (GW 3 F_r75 43 0 I_r75 [] = true) := ⟨by decide +kernel⟩
private lemma n73 (hP : PatsOK PATS) : Ext F_r75 43 0 3 :=
  (runV hP R_r75 c_w86.down (by decide) (by decide))

private def c_w87 : PLift (GW 4 F_r69 43 0 I_r69 [] = true) := ⟨by decide +kernel⟩
private lemma n74 (hP : PatsOK PATS) : Ext F_r69 33 0 4 :=
  (ext_split (ext_split (runV hP R_r69 c_w79.down (by decide) (by decide)) (ext_peel (fs := F_r69) (p := 37) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r69) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n68 hP, n69 hP, n70 hP]) (by decide))) (ext_split (runV hP R_r69 c_w83.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r69) (p := 41) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r69) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n71 hP, n72 hP, n73 hP]) (by decide)) (runV hP R_r69 c_w87.down (by decide) (by decide)))))

noncomputable def F_r76 : List (ℕ × ℕ) := F_r8 ++ [(31, 5)]
noncomputable def I_r76 : List (ℕ × ℕ) := mch I_r8 31 5
private theorem R_r76 : VR F_r76 I_r76 := vr_d V_r8 pq31 (by decide +kernel) (by decide) rfl
private def c_w88 : PLift (GW 4 F_r76 33 41 I_r76 [] = true) := ⟨by decide +kernel⟩
private def c_w89 : PLift (GW 4 F_r76 41 0 I_r76 [] = true) := ⟨by decide +kernel⟩
private lemma n75 (hP : PatsOK PATS) : Ext F_r76 33 0 4 :=
  (ext_split (runV hP R_r76 c_w88.down (by decide) (by decide)) (runV hP R_r76 c_w89.down (by decide) (by decide)))

noncomputable def F_r77 : List (ℕ × ℕ) := F_r8 ++ [(31, 6)]
noncomputable def I_r77 : List (ℕ × ℕ) := mch I_r8 31 6
private theorem R_r77 : VR F_r77 I_r77 := vr_d V_r8 pq31 (by decide +kernel) (by decide) rfl
private def c_w90 : PLift (GW 4 F_r77 33 0 I_r77 [] = true) := ⟨by decide +kernel⟩
private lemma n76 (hP : PatsOK PATS) : Ext F_r77 33 0 4 :=
  (runV hP R_r77 c_w90.down (by decide) (by decide))

noncomputable def F_r78 : List (ℕ × ℕ) := F_r8 ++ [(31, 7)]
noncomputable def I_r78 : List (ℕ × ℕ) := mch I_r8 31 7
private theorem R_r78 : VR F_r78 I_r78 := vr_d V_r8 pq31 (by decide +kernel) (by decide) rfl
private def c_w91 : PLift (GW 4 F_r78 33 0 I_r78 [] = true) := ⟨by decide +kernel⟩
private lemma n77 (hP : PatsOK PATS) : Ext F_r78 33 0 4 :=
  (runV hP R_r78 c_w91.down (by decide) (by decide))

private def c_w92 : PLift (GW 5 F_r8 33 0 I_r8 [] = true) := ⟨by decide +kernel⟩
private lemma n78 (hP : PatsOK PATS) : Ext F_r8 31 0 5 :=
  (ext_split (ext_peel (fs := F_r8) (p := 31) (E := 7) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r8) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n37 hP, n58 hP, n67 hP, n74 hP, n75 hP, n76 hP, n77 hP]) (by decide)) (runV hP V_r8 c_w92.down (by decide) (by decide)))

private def F_r79 : List (ℕ × ℕ) := [(3, 1), (7, 3), (11, 1), (17, 1)]
private def I_r79 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 8), (10, 12), (14, 15), (17, 22), (24, 25), (27, 29), (31, 153146), (153148, 153150), (153152, 153153), (153155, 153160), (153162, 153163), (153165, 153167), (153169, 153170), (153173, 153174), (153176, 153177), (192423, 192424), (192426, 192427), (192430, 192431), (192433, 192435), (192437, 192438), (192440, 192445), (192447, 192448), (192450, 192452), (192454, 345569), (345571, 345573), (345575, 345576), (345578, 345583), (345585, 345586), (345588, 345590), (345592, 345593), (345596, 345597), (345599, 345600)]
private def K_r79_0 : PLift (subsetSumIvs ((divsS F_r79).drop 0) = I_r79) := ⟨by decide +kernel⟩
private def W_r79 : PLift (RootT F_r79 F_r79 = true) := ⟨by decide +kernel⟩
private theorem V_r79 : VR F_r79 I_r79 := vr_chunk K_r79_0.down W_r79.down
noncomputable def F_r80 : List (ℕ × ℕ) := F_r79 ++ [(31, 1)]
noncomputable def I_r80 : List (ℕ × ℕ) := mch I_r79 31 1
private theorem R_r80 : VR F_r80 I_r80 := vr_d V_r79 pq31 (by decide +kernel) (by decide) rfl
private def c_w93 : PLift (GW 4 F_r80 33 37 I_r80 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r81 : List (ℕ × ℕ) := F_r80 ++ [(37, 1)]
noncomputable def I_r81 : List (ℕ × ℕ) := mch I_r80 37 1
private theorem R_r81 : VR F_r81 I_r81 := vr_d R_r80 pq37 (by decide +kernel) (by decide) rfl
private def c_w94 : PLift (GW 3 F_r81 39 41 I_r81 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r82 : List (ℕ × ℕ) := F_r81 ++ [(41, 1)]
noncomputable def I_r82 : List (ℕ × ℕ) := mch I_r81 41 1
private theorem R_r82 : VR F_r82 I_r82 := vr_d R_r81 pq41 (by decide +kernel) (by decide) rfl
private def c_w95 : PLift (GW 2 F_r82 43 0 I_r82 [] = true) := ⟨by decide +kernel⟩
private lemma n79 (hP : PatsOK PATS) : Ext F_r82 43 0 2 :=
  (runV hP R_r82 c_w95.down (by decide) (by decide))

noncomputable def F_r83 : List (ℕ × ℕ) := F_r81 ++ [(41, 2)]
noncomputable def I_r83 : List (ℕ × ℕ) := mch I_r81 41 2
private theorem R_r83 : VR F_r83 I_r83 := vr_d R_r81 pq41 (by decide +kernel) (by decide) rfl
private def c_w96 : PLift (GW 2 F_r83 43 0 I_r83 [] = true) := ⟨by decide +kernel⟩
private lemma n80 (hP : PatsOK PATS) : Ext F_r83 43 0 2 :=
  (runV hP R_r83 c_w96.down (by decide) (by decide))

noncomputable def F_r84 : List (ℕ × ℕ) := F_r81 ++ [(41, 3)]
noncomputable def I_r84 : List (ℕ × ℕ) := mch I_r81 41 3
private theorem R_r84 : VR F_r84 I_r84 := vr_d R_r81 pq41 (by decide +kernel) (by decide) rfl
private def c_w97 : PLift (GW 2 F_r84 43 0 I_r84 [] = true) := ⟨by decide +kernel⟩
private lemma n81 (hP : PatsOK PATS) : Ext F_r84 43 0 2 :=
  (runV hP R_r84 c_w97.down (by decide) (by decide))

noncomputable def F_r85 : List (ℕ × ℕ) := F_r81 ++ [(41, 4)]
noncomputable def I_r85 : List (ℕ × ℕ) := mch I_r81 41 4
private theorem R_r85 : VR F_r85 I_r85 := vr_d R_r81 pq41 (by decide +kernel) (by decide) rfl
private def c_w98 : PLift (GW 2 F_r85 43 0 I_r85 [] = true) := ⟨by decide +kernel⟩
private lemma n82 (hP : PatsOK PATS) : Ext F_r85 43 0 2 :=
  (runV hP R_r85 c_w98.down (by decide) (by decide))

noncomputable def F_r86 : List (ℕ × ℕ) := F_r81 ++ [(41, 5)]
noncomputable def I_r86 : List (ℕ × ℕ) := mch I_r81 41 5
private theorem R_r86 : VR F_r86 I_r86 := vr_d R_r81 pq41 (by decide +kernel) (by decide) rfl
private def c_w99 : PLift (GW 2 F_r86 43 0 I_r86 [] = true) := ⟨by decide +kernel⟩
private lemma n83 (hP : PatsOK PATS) : Ext F_r86 43 0 2 :=
  (runV hP R_r86 c_w99.down (by decide) (by decide))

private def c_w100 : PLift (GW 3 F_r81 43 0 I_r81 [] = true) := ⟨by decide +kernel⟩
private lemma n84 (hP : PatsOK PATS) : Ext F_r81 39 0 3 :=
  (ext_split (runV hP R_r81 c_w94.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r81) (p := 41) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r81) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n79 hP, n80 hP, n81 hP, n82 hP, n83 hP]) (by decide)) (runV hP R_r81 c_w100.down (by decide) (by decide))))

noncomputable def F_r87 : List (ℕ × ℕ) := F_r80 ++ [(37, 2)]
noncomputable def I_r87 : List (ℕ × ℕ) := mch I_r80 37 2
private theorem R_r87 : VR F_r87 I_r87 := vr_d R_r80 pq37 (by decide +kernel) (by decide) rfl
private def c_w101 : PLift (GW 3 F_r87 39 0 I_r87 [] = true) := ⟨by decide +kernel⟩
private lemma n85 (hP : PatsOK PATS) : Ext F_r87 39 0 3 :=
  (runV hP R_r87 c_w101.down (by decide) (by decide))

noncomputable def F_r88 : List (ℕ × ℕ) := F_r80 ++ [(37, 3)]
noncomputable def I_r88 : List (ℕ × ℕ) := mch I_r80 37 3
private theorem R_r88 : VR F_r88 I_r88 := vr_d R_r80 pq37 (by decide +kernel) (by decide) rfl
private def c_w102 : PLift (GW 3 F_r88 39 0 I_r88 [] = true) := ⟨by decide +kernel⟩
private lemma n86 (hP : PatsOK PATS) : Ext F_r88 39 0 3 :=
  (runV hP R_r88 c_w102.down (by decide) (by decide))

noncomputable def F_r89 : List (ℕ × ℕ) := F_r80 ++ [(37, 4)]
noncomputable def I_r89 : List (ℕ × ℕ) := mch I_r80 37 4
private theorem R_r89 : VR F_r89 I_r89 := vr_d R_r80 pq37 (by decide +kernel) (by decide) rfl
private def c_w103 : PLift (GW 3 F_r89 39 0 I_r89 [] = true) := ⟨by decide +kernel⟩
private lemma n87 (hP : PatsOK PATS) : Ext F_r89 39 0 3 :=
  (runV hP R_r89 c_w103.down (by decide) (by decide))

noncomputable def F_r90 : List (ℕ × ℕ) := F_r80 ++ [(37, 5)]
noncomputable def I_r90 : List (ℕ × ℕ) := mch I_r80 37 5
private theorem R_r90 : VR F_r90 I_r90 := vr_d R_r80 pq37 (by decide +kernel) (by decide) rfl
private def c_w104 : PLift (GW 3 F_r90 39 0 I_r90 [] = true) := ⟨by decide +kernel⟩
private lemma n88 (hP : PatsOK PATS) : Ext F_r90 39 0 3 :=
  (runV hP R_r90 c_w104.down (by decide) (by decide))

noncomputable def F_r91 : List (ℕ × ℕ) := F_r80 ++ [(37, 6)]
noncomputable def I_r91 : List (ℕ × ℕ) := mch I_r80 37 6
private theorem R_r91 : VR F_r91 I_r91 := vr_d R_r80 pq37 (by decide +kernel) (by decide) rfl
private def c_w105 : PLift (GW 3 F_r91 39 0 I_r91 [] = true) := ⟨by decide +kernel⟩
private lemma n89 (hP : PatsOK PATS) : Ext F_r91 39 0 3 :=
  (runV hP R_r91 c_w105.down (by decide) (by decide))

private def c_w106 : PLift (GW 4 F_r80 39 41 I_r80 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r92 : List (ℕ × ℕ) := F_r80 ++ [(41, 1)]
noncomputable def I_r92 : List (ℕ × ℕ) := mch I_r80 41 1
private theorem R_r92 : VR F_r92 I_r92 := vr_d R_r80 pq41 (by decide +kernel) (by decide) rfl
private def c_w107 : PLift (GW 3 F_r92 43 47 I_r92 [] = true) := ⟨by decide +kernel⟩
private def c_w108 : PLift (GW 3 F_r92 47 0 I_r92 [] = true) := ⟨by decide +kernel⟩
private lemma n90 (hP : PatsOK PATS) : Ext F_r92 43 0 3 :=
  (ext_split (runV hP R_r92 c_w107.down (by decide) (by decide)) (runV hP R_r92 c_w108.down (by decide) (by decide)))

noncomputable def F_r93 : List (ℕ × ℕ) := F_r80 ++ [(41, 2)]
noncomputable def I_r93 : List (ℕ × ℕ) := mch I_r80 41 2
private theorem R_r93 : VR F_r93 I_r93 := vr_d R_r80 pq41 (by decide +kernel) (by decide) rfl
private def c_w109 : PLift (GW 3 F_r93 43 53 I_r93 [] = true) := ⟨by decide +kernel⟩
private def c_w110 : PLift (GW 3 F_r93 53 0 I_r93 [] = true) := ⟨by decide +kernel⟩
private lemma n91 (hP : PatsOK PATS) : Ext F_r93 43 0 3 :=
  (ext_split (runV hP R_r93 c_w109.down (by decide) (by decide)) (runV hP R_r93 c_w110.down (by decide) (by decide)))

noncomputable def F_r94 : List (ℕ × ℕ) := F_r80 ++ [(41, 3)]
noncomputable def I_r94 : List (ℕ × ℕ) := mch I_r80 41 3
private theorem R_r94 : VR F_r94 I_r94 := vr_d R_r80 pq41 (by decide +kernel) (by decide) rfl
private def c_w111 : PLift (GW 3 F_r94 43 0 I_r94 [] = true) := ⟨by decide +kernel⟩
private lemma n92 (hP : PatsOK PATS) : Ext F_r94 43 0 3 :=
  (runV hP R_r94 c_w111.down (by decide) (by decide))

noncomputable def F_r95 : List (ℕ × ℕ) := F_r80 ++ [(41, 4)]
noncomputable def I_r95 : List (ℕ × ℕ) := mch I_r80 41 4
private theorem R_r95 : VR F_r95 I_r95 := vr_d R_r80 pq41 (by decide +kernel) (by decide) rfl
private def c_w112 : PLift (GW 3 F_r95 43 0 I_r95 [] = true) := ⟨by decide +kernel⟩
private lemma n93 (hP : PatsOK PATS) : Ext F_r95 43 0 3 :=
  (runV hP R_r95 c_w112.down (by decide) (by decide))

noncomputable def F_r96 : List (ℕ × ℕ) := F_r80 ++ [(41, 5)]
noncomputable def I_r96 : List (ℕ × ℕ) := mch I_r80 41 5
private theorem R_r96 : VR F_r96 I_r96 := vr_d R_r80 pq41 (by decide +kernel) (by decide) rfl
private def c_w113 : PLift (GW 3 F_r96 43 0 I_r96 [] = true) := ⟨by decide +kernel⟩
private lemma n94 (hP : PatsOK PATS) : Ext F_r96 43 0 3 :=
  (runV hP R_r96 c_w113.down (by decide) (by decide))

noncomputable def F_r97 : List (ℕ × ℕ) := F_r80 ++ [(43, 1)]
noncomputable def I_r97 : List (ℕ × ℕ) := mch I_r80 43 1
private theorem R_r97 : VR F_r97 I_r97 := vr_d R_r80 pq43 (by decide +kernel) (by decide) rfl
private def c_w114 : PLift (GW 3 F_r97 45 0 I_r97 [] = true) := ⟨by decide +kernel⟩
private lemma n95 (hP : PatsOK PATS) : Ext F_r97 45 0 3 :=
  (runV hP R_r97 c_w114.down (by decide) (by decide))

noncomputable def F_r98 : List (ℕ × ℕ) := F_r80 ++ [(43, 2)]
noncomputable def I_r98 : List (ℕ × ℕ) := mch I_r80 43 2
private theorem R_r98 : VR F_r98 I_r98 := vr_d R_r80 pq43 (by decide +kernel) (by decide) rfl
private def c_w115 : PLift (GW 3 F_r98 45 0 I_r98 [] = true) := ⟨by decide +kernel⟩
private lemma n96 (hP : PatsOK PATS) : Ext F_r98 45 0 3 :=
  (runV hP R_r98 c_w115.down (by decide) (by decide))

noncomputable def F_r99 : List (ℕ × ℕ) := F_r80 ++ [(43, 3)]
noncomputable def I_r99 : List (ℕ × ℕ) := mch I_r80 43 3
private theorem R_r99 : VR F_r99 I_r99 := vr_d R_r80 pq43 (by decide +kernel) (by decide) rfl
private def c_w116 : PLift (GW 3 F_r99 45 0 I_r99 [] = true) := ⟨by decide +kernel⟩
private lemma n97 (hP : PatsOK PATS) : Ext F_r99 45 0 3 :=
  (runV hP R_r99 c_w116.down (by decide) (by decide))

noncomputable def F_r100 : List (ℕ × ℕ) := F_r80 ++ [(43, 4)]
noncomputable def I_r100 : List (ℕ × ℕ) := mch I_r80 43 4
private theorem R_r100 : VR F_r100 I_r100 := vr_d R_r80 pq43 (by decide +kernel) (by decide) rfl
private def c_w117 : PLift (GW 3 F_r100 45 0 I_r100 [] = true) := ⟨by decide +kernel⟩
private lemma n98 (hP : PatsOK PATS) : Ext F_r100 45 0 3 :=
  (runV hP R_r100 c_w117.down (by decide) (by decide))

noncomputable def F_r101 : List (ℕ × ℕ) := F_r80 ++ [(43, 5)]
noncomputable def I_r101 : List (ℕ × ℕ) := mch I_r80 43 5
private theorem R_r101 : VR F_r101 I_r101 := vr_d R_r80 pq43 (by decide +kernel) (by decide) rfl
private def c_w118 : PLift (GW 3 F_r101 45 0 I_r101 [] = true) := ⟨by decide +kernel⟩
private lemma n99 (hP : PatsOK PATS) : Ext F_r101 45 0 3 :=
  (runV hP R_r101 c_w118.down (by decide) (by decide))

private def c_w119 : PLift (GW 4 F_r80 45 0 I_r80 [] = true) := ⟨by decide +kernel⟩
private lemma n100 (hP : PatsOK PATS) : Ext F_r80 33 0 4 :=
  (ext_split (ext_split (runV hP R_r80 c_w93.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r80) (p := 37) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r80) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n84 hP, n85 hP, n86 hP, n87 hP, n88 hP, n89 hP]) (by decide)) (runV hP R_r80 c_w106.down (by decide) (by decide)))) (ext_split (ext_peel (fs := F_r80) (p := 41) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r80) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n90 hP, n91 hP, n92 hP, n93 hP, n94 hP]) (by decide)) (ext_split (ext_peel (fs := F_r80) (p := 43) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r80) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n95 hP, n96 hP, n97 hP, n98 hP, n99 hP]) (by decide)) (runV hP R_r80 c_w119.down (by decide) (by decide)))))

noncomputable def F_r102 : List (ℕ × ℕ) := F_r79 ++ [(31, 2)]
noncomputable def I_r102 : List (ℕ × ℕ) := mch I_r79 31 2
private theorem R_r102 : VR F_r102 I_r102 := vr_d V_r79 pq31 (by decide +kernel) (by decide) rfl
private def c_w120 : PLift (GW 4 F_r102 33 37 I_r102 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r103 : List (ℕ × ℕ) := F_r102 ++ [(37, 1)]
noncomputable def I_r103 : List (ℕ × ℕ) := mch I_r102 37 1
private theorem R_r103 : VR F_r103 I_r103 := vr_d R_r102 pq37 (by decide +kernel) (by decide) rfl
private def c_w121 : PLift (GW 3 F_r103 39 0 I_r103 [] = true) := ⟨by decide +kernel⟩
private lemma n101 (hP : PatsOK PATS) : Ext F_r103 39 0 3 :=
  (runV hP R_r103 c_w121.down (by decide) (by decide))

noncomputable def F_r104 : List (ℕ × ℕ) := F_r102 ++ [(37, 2)]
noncomputable def I_r104 : List (ℕ × ℕ) := mch I_r102 37 2
private theorem R_r104 : VR F_r104 I_r104 := vr_d R_r102 pq37 (by decide +kernel) (by decide) rfl
private def c_w122 : PLift (GW 3 F_r104 39 0 I_r104 [] = true) := ⟨by decide +kernel⟩
private lemma n102 (hP : PatsOK PATS) : Ext F_r104 39 0 3 :=
  (runV hP R_r104 c_w122.down (by decide) (by decide))

noncomputable def F_r105 : List (ℕ × ℕ) := F_r102 ++ [(37, 3)]
noncomputable def I_r105 : List (ℕ × ℕ) := mch I_r102 37 3
private theorem R_r105 : VR F_r105 I_r105 := vr_d R_r102 pq37 (by decide +kernel) (by decide) rfl
private def c_w123 : PLift (GW 3 F_r105 39 0 I_r105 [] = true) := ⟨by decide +kernel⟩
private lemma n103 (hP : PatsOK PATS) : Ext F_r105 39 0 3 :=
  (runV hP R_r105 c_w123.down (by decide) (by decide))

noncomputable def F_r106 : List (ℕ × ℕ) := F_r102 ++ [(37, 4)]
noncomputable def I_r106 : List (ℕ × ℕ) := mch I_r102 37 4
private theorem R_r106 : VR F_r106 I_r106 := vr_d R_r102 pq37 (by decide +kernel) (by decide) rfl
private def c_w124 : PLift (GW 3 F_r106 39 0 I_r106 [] = true) := ⟨by decide +kernel⟩
private lemma n104 (hP : PatsOK PATS) : Ext F_r106 39 0 3 :=
  (runV hP R_r106 c_w124.down (by decide) (by decide))

noncomputable def F_r107 : List (ℕ × ℕ) := F_r102 ++ [(37, 5)]
noncomputable def I_r107 : List (ℕ × ℕ) := mch I_r102 37 5
private theorem R_r107 : VR F_r107 I_r107 := vr_d R_r102 pq37 (by decide +kernel) (by decide) rfl
private def c_w125 : PLift (GW 3 F_r107 39 0 I_r107 [] = true) := ⟨by decide +kernel⟩
private lemma n105 (hP : PatsOK PATS) : Ext F_r107 39 0 3 :=
  (runV hP R_r107 c_w125.down (by decide) (by decide))

private def c_w126 : PLift (GW 4 F_r102 39 41 I_r102 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r108 : List (ℕ × ℕ) := F_r102 ++ [(41, 1)]
noncomputable def I_r108 : List (ℕ × ℕ) := mch I_r102 41 1
private theorem R_r108 : VR F_r108 I_r108 := vr_d R_r102 pq41 (by decide +kernel) (by decide) rfl
private def c_w127 : PLift (GW 3 F_r108 43 47 I_r108 [] = true) := ⟨by decide +kernel⟩
private def c_w128 : PLift (GW 3 F_r108 47 0 I_r108 [[3341, 2966, 2830, 1795, 221, 201, 2, 0]] = true) := ⟨by decide +kernel⟩
private lemma n106 (hP : PatsOK PATS) : Ext F_r108 43 0 3 :=
  (ext_split (runV hP R_r108 c_w127.down (by decide) (by decide)) (runV hP R_r108 c_w128.down (by decide) (by decide)))

noncomputable def F_r109 : List (ℕ × ℕ) := F_r102 ++ [(41, 2)]
noncomputable def I_r109 : List (ℕ × ℕ) := mch I_r102 41 2
private theorem R_r109 : VR F_r109 I_r109 := vr_d R_r102 pq41 (by decide +kernel) (by decide) rfl
private def c_w129 : PLift (GW 3 F_r109 43 0 I_r109 [] = true) := ⟨by decide +kernel⟩
private lemma n107 (hP : PatsOK PATS) : Ext F_r109 43 0 3 :=
  (runV hP R_r109 c_w129.down (by decide) (by decide))

noncomputable def F_r110 : List (ℕ × ℕ) := F_r102 ++ [(41, 3)]
noncomputable def I_r110 : List (ℕ × ℕ) := mch I_r102 41 3
private theorem R_r110 : VR F_r110 I_r110 := vr_d R_r102 pq41 (by decide +kernel) (by decide) rfl
private def c_w130 : PLift (GW 3 F_r110 43 0 I_r110 [] = true) := ⟨by decide +kernel⟩
private lemma n108 (hP : PatsOK PATS) : Ext F_r110 43 0 3 :=
  (runV hP R_r110 c_w130.down (by decide) (by decide))

noncomputable def F_r111 : List (ℕ × ℕ) := F_r102 ++ [(41, 4)]
noncomputable def I_r111 : List (ℕ × ℕ) := mch I_r102 41 4
private theorem R_r111 : VR F_r111 I_r111 := vr_d R_r102 pq41 (by decide +kernel) (by decide) rfl
private def c_w131 : PLift (GW 3 F_r111 43 0 I_r111 [] = true) := ⟨by decide +kernel⟩
private lemma n109 (hP : PatsOK PATS) : Ext F_r111 43 0 3 :=
  (runV hP R_r111 c_w131.down (by decide) (by decide))

noncomputable def F_r112 : List (ℕ × ℕ) := F_r102 ++ [(43, 1)]
noncomputable def I_r112 : List (ℕ × ℕ) := mch I_r102 43 1
private theorem R_r112 : VR F_r112 I_r112 := vr_d R_r102 pq43 (by decide +kernel) (by decide) rfl
private def c_w132 : PLift (GW 3 F_r112 45 0 I_r112 [] = true) := ⟨by decide +kernel⟩
private lemma n110 (hP : PatsOK PATS) : Ext F_r112 45 0 3 :=
  (runV hP R_r112 c_w132.down (by decide) (by decide))

noncomputable def F_r113 : List (ℕ × ℕ) := F_r102 ++ [(43, 2)]
noncomputable def I_r113 : List (ℕ × ℕ) := mch I_r102 43 2
private theorem R_r113 : VR F_r113 I_r113 := vr_d R_r102 pq43 (by decide +kernel) (by decide) rfl
private def c_w133 : PLift (GW 3 F_r113 45 0 I_r113 [] = true) := ⟨by decide +kernel⟩
private lemma n111 (hP : PatsOK PATS) : Ext F_r113 45 0 3 :=
  (runV hP R_r113 c_w133.down (by decide) (by decide))

noncomputable def F_r114 : List (ℕ × ℕ) := F_r102 ++ [(43, 3)]
noncomputable def I_r114 : List (ℕ × ℕ) := mch I_r102 43 3
private theorem R_r114 : VR F_r114 I_r114 := vr_d R_r102 pq43 (by decide +kernel) (by decide) rfl
private def c_w134 : PLift (GW 3 F_r114 45 0 I_r114 [] = true) := ⟨by decide +kernel⟩
private lemma n112 (hP : PatsOK PATS) : Ext F_r114 45 0 3 :=
  (runV hP R_r114 c_w134.down (by decide) (by decide))

noncomputable def F_r115 : List (ℕ × ℕ) := F_r102 ++ [(43, 4)]
noncomputable def I_r115 : List (ℕ × ℕ) := mch I_r102 43 4
private theorem R_r115 : VR F_r115 I_r115 := vr_d R_r102 pq43 (by decide +kernel) (by decide) rfl
private def c_w135 : PLift (GW 3 F_r115 45 0 I_r115 [] = true) := ⟨by decide +kernel⟩
private lemma n113 (hP : PatsOK PATS) : Ext F_r115 45 0 3 :=
  (runV hP R_r115 c_w135.down (by decide) (by decide))

private def c_w136 : PLift (GW 4 F_r102 45 0 I_r102 [] = true) := ⟨by decide +kernel⟩
private lemma n114 (hP : PatsOK PATS) : Ext F_r102 33 0 4 :=
  (ext_split (ext_split (runV hP R_r102 c_w120.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r102) (p := 37) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r102) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n101 hP, n102 hP, n103 hP, n104 hP, n105 hP]) (by decide)) (runV hP R_r102 c_w126.down (by decide) (by decide)))) (ext_split (ext_peel (fs := F_r102) (p := 41) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r102) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n106 hP, n107 hP, n108 hP, n109 hP]) (by decide)) (ext_split (ext_peel (fs := F_r102) (p := 43) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r102) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n110 hP, n111 hP, n112 hP, n113 hP]) (by decide)) (runV hP R_r102 c_w136.down (by decide) (by decide)))))

noncomputable def F_r116 : List (ℕ × ℕ) := F_r79 ++ [(31, 3)]
noncomputable def I_r116 : List (ℕ × ℕ) := mch I_r79 31 3
private theorem R_r116 : VR F_r116 I_r116 := vr_d V_r79 pq31 (by decide +kernel) (by decide) rfl
private def c_w137 : PLift (GW 4 F_r116 33 37 I_r116 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r117 : List (ℕ × ℕ) := F_r116 ++ [(37, 1)]
noncomputable def I_r117 : List (ℕ × ℕ) := mch I_r116 37 1
private theorem R_r117 : VR F_r117 I_r117 := vr_d R_r116 pq37 (by decide +kernel) (by decide) rfl
private def c_w138 : PLift (GW 3 F_r117 39 0 I_r117 [] = true) := ⟨by decide +kernel⟩
private lemma n115 (hP : PatsOK PATS) : Ext F_r117 39 0 3 :=
  (runV hP R_r117 c_w138.down (by decide) (by decide))

noncomputable def F_r118 : List (ℕ × ℕ) := F_r116 ++ [(37, 2)]
noncomputable def I_r118 : List (ℕ × ℕ) := mch I_r116 37 2
private theorem R_r118 : VR F_r118 I_r118 := vr_d R_r116 pq37 (by decide +kernel) (by decide) rfl
private def c_w139 : PLift (GW 3 F_r118 39 0 I_r118 [] = true) := ⟨by decide +kernel⟩
private lemma n116 (hP : PatsOK PATS) : Ext F_r118 39 0 3 :=
  (runV hP R_r118 c_w139.down (by decide) (by decide))

noncomputable def F_r119 : List (ℕ × ℕ) := F_r116 ++ [(37, 3)]
noncomputable def I_r119 : List (ℕ × ℕ) := mch I_r116 37 3
private theorem R_r119 : VR F_r119 I_r119 := vr_d R_r116 pq37 (by decide +kernel) (by decide) rfl
private def c_w140 : PLift (GW 3 F_r119 39 0 I_r119 [] = true) := ⟨by decide +kernel⟩
private lemma n117 (hP : PatsOK PATS) : Ext F_r119 39 0 3 :=
  (runV hP R_r119 c_w140.down (by decide) (by decide))

noncomputable def F_r120 : List (ℕ × ℕ) := F_r116 ++ [(37, 4)]
noncomputable def I_r120 : List (ℕ × ℕ) := mch I_r116 37 4
private theorem R_r120 : VR F_r120 I_r120 := vr_d R_r116 pq37 (by decide +kernel) (by decide) rfl
private def c_w141 : PLift (GW 3 F_r120 39 0 I_r120 [] = true) := ⟨by decide +kernel⟩
private lemma n118 (hP : PatsOK PATS) : Ext F_r120 39 0 3 :=
  (runV hP R_r120 c_w141.down (by decide) (by decide))

private def c_w142 : PLift (GW 4 F_r116 39 41 I_r116 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r121 : List (ℕ × ℕ) := F_r116 ++ [(41, 1)]
noncomputable def I_r121 : List (ℕ × ℕ) := mch I_r116 41 1
private theorem R_r121 : VR F_r121 I_r121 := vr_d R_r116 pq41 (by decide +kernel) (by decide) rfl
private def c_w143 : PLift (GW 3 F_r121 43 0 I_r121 [] = true) := ⟨by decide +kernel⟩
private lemma n119 (hP : PatsOK PATS) : Ext F_r121 43 0 3 :=
  (runV hP R_r121 c_w143.down (by decide) (by decide))

noncomputable def F_r122 : List (ℕ × ℕ) := F_r116 ++ [(41, 2)]
noncomputable def I_r122 : List (ℕ × ℕ) := mch I_r116 41 2
private theorem R_r122 : VR F_r122 I_r122 := vr_d R_r116 pq41 (by decide +kernel) (by decide) rfl
private def c_w144 : PLift (GW 3 F_r122 43 0 I_r122 [] = true) := ⟨by decide +kernel⟩
private lemma n120 (hP : PatsOK PATS) : Ext F_r122 43 0 3 :=
  (runV hP R_r122 c_w144.down (by decide) (by decide))

noncomputable def F_r123 : List (ℕ × ℕ) := F_r116 ++ [(41, 3)]
noncomputable def I_r123 : List (ℕ × ℕ) := mch I_r116 41 3
private theorem R_r123 : VR F_r123 I_r123 := vr_d R_r116 pq41 (by decide +kernel) (by decide) rfl
private def c_w145 : PLift (GW 3 F_r123 43 0 I_r123 [] = true) := ⟨by decide +kernel⟩
private lemma n121 (hP : PatsOK PATS) : Ext F_r123 43 0 3 :=
  (runV hP R_r123 c_w145.down (by decide) (by decide))

private def c_w146 : PLift (GW 4 F_r116 43 0 I_r116 [] = true) := ⟨by decide +kernel⟩
private lemma n122 (hP : PatsOK PATS) : Ext F_r116 33 0 4 :=
  (ext_split (ext_split (runV hP R_r116 c_w137.down (by decide) (by decide)) (ext_peel (fs := F_r116) (p := 37) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r116) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n115 hP, n116 hP, n117 hP, n118 hP]) (by decide))) (ext_split (runV hP R_r116 c_w142.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r116) (p := 41) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r116) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n119 hP, n120 hP, n121 hP]) (by decide)) (runV hP R_r116 c_w146.down (by decide) (by decide)))))

noncomputable def F_r124 : List (ℕ × ℕ) := F_r79 ++ [(31, 4)]
noncomputable def I_r124 : List (ℕ × ℕ) := mch I_r79 31 4
private theorem R_r124 : VR F_r124 I_r124 := vr_d V_r79 pq31 (by decide +kernel) (by decide) rfl
private def c_w147 : PLift (GW 4 F_r124 33 41 I_r124 [] = true) := ⟨by decide +kernel⟩
private def c_w148 : PLift (GW 4 F_r124 41 43 I_r124 [] = true) := ⟨by decide +kernel⟩
private def c_w149 : PLift (GW 4 F_r124 43 0 I_r124 [] = true) := ⟨by decide +kernel⟩
private lemma n123 (hP : PatsOK PATS) : Ext F_r124 33 0 4 :=
  (ext_split (runV hP R_r124 c_w147.down (by decide) (by decide)) (ext_split (runV hP R_r124 c_w148.down (by decide) (by decide)) (runV hP R_r124 c_w149.down (by decide) (by decide))))

noncomputable def F_r125 : List (ℕ × ℕ) := F_r79 ++ [(31, 5)]
noncomputable def I_r125 : List (ℕ × ℕ) := mch I_r79 31 5
private theorem R_r125 : VR F_r125 I_r125 := vr_d V_r79 pq31 (by decide +kernel) (by decide) rfl
private def c_w150 : PLift (GW 4 F_r125 33 0 I_r125 [] = true) := ⟨by decide +kernel⟩
private lemma n124 (hP : PatsOK PATS) : Ext F_r125 33 0 4 :=
  (runV hP R_r125 c_w150.down (by decide) (by decide))

noncomputable def F_r126 : List (ℕ × ℕ) := F_r79 ++ [(31, 6)]
noncomputable def I_r126 : List (ℕ × ℕ) := mch I_r79 31 6
private theorem R_r126 : VR F_r126 I_r126 := vr_d V_r79 pq31 (by decide +kernel) (by decide) rfl
private def c_w151 : PLift (GW 4 F_r126 33 0 I_r126 [] = true) := ⟨by decide +kernel⟩
private lemma n125 (hP : PatsOK PATS) : Ext F_r126 33 0 4 :=
  (runV hP R_r126 c_w151.down (by decide) (by decide))

private def c_w152 : PLift (GW 5 F_r79 33 0 I_r79 [] = true) := ⟨by decide +kernel⟩
private lemma n126 (hP : PatsOK PATS) : Ext F_r79 31 0 5 :=
  (ext_split (ext_peel (fs := F_r79) (p := 31) (E := 6) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r79) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n100 hP, n114 hP, n122 hP, n123 hP, n124 hP, n125 hP]) (by decide)) (runV hP V_r79 c_w152.down (by decide) (by decide)))

private def F_r127 : List (ℕ × ℕ) := [(3, 1), (7, 4), (11, 1), (17, 1)]
private def I_r127 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 8), (10, 12), (14, 15), (17, 22), (24, 25), (27, 29), (31, 1073072), (1073074, 1073076), (1073078, 1073079), (1073081, 1073086), (1073088, 1073089), (1073091, 1073093), (1073095, 1073096), (1073099, 1073100), (1073102, 1073103), (1346961, 1346962), (1346964, 1346965), (1346968, 1346969), (1346971, 1346973), (1346975, 1346976), (1346978, 1346983), (1346985, 1346986), (1346988, 1346990), (1346992, 2420033), (2420035, 2420037), (2420039, 2420040), (2420042, 2420047), (2420049, 2420050), (2420052, 2420054), (2420056, 2420057), (2420060, 2420061), (2420063, 2420064)]
private def K_r127_0 : PLift (subsetSumIvs ((divsS F_r127).drop 0) = I_r127) := ⟨by decide +kernel⟩
private def W_r127 : PLift (RootT F_r127 F_r127 = true) := ⟨by decide +kernel⟩
private theorem V_r127 : VR F_r127 I_r127 := vr_chunk K_r127_0.down W_r127.down
noncomputable def F_r128 : List (ℕ × ℕ) := F_r127 ++ [(31, 1)]
noncomputable def I_r128 : List (ℕ × ℕ) := mch I_r127 31 1
private theorem R_r128 : VR F_r128 I_r128 := vr_d V_r127 pq31 (by decide +kernel) (by decide) rfl
private def c_w153 : PLift (GW 4 F_r128 33 37 I_r128 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r129 : List (ℕ × ℕ) := F_r128 ++ [(37, 1)]
noncomputable def I_r129 : List (ℕ × ℕ) := mch I_r128 37 1
private theorem R_r129 : VR F_r129 I_r129 := vr_d R_r128 pq37 (by decide +kernel) (by decide) rfl
private def c_w154 : PLift (GW 3 F_r129 39 41 I_r129 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r130 : List (ℕ × ℕ) := F_r129 ++ [(41, 1)]
noncomputable def I_r130 : List (ℕ × ℕ) := mch I_r129 41 1
private theorem R_r130 : VR F_r130 I_r130 := vr_d R_r129 pq41 (by decide +kernel) (by decide) rfl
private def c_w155 : PLift (GW 2 F_r130 43 0 I_r130 [] = true) := ⟨by decide +kernel⟩
private lemma n127 (hP : PatsOK PATS) : Ext F_r130 43 0 2 :=
  (runV hP R_r130 c_w155.down (by decide) (by decide))

noncomputable def F_r131 : List (ℕ × ℕ) := F_r129 ++ [(41, 2)]
noncomputable def I_r131 : List (ℕ × ℕ) := mch I_r129 41 2
private theorem R_r131 : VR F_r131 I_r131 := vr_d R_r129 pq41 (by decide +kernel) (by decide) rfl
private def c_w156 : PLift (GW 2 F_r131 43 0 I_r131 [] = true) := ⟨by decide +kernel⟩
private lemma n128 (hP : PatsOK PATS) : Ext F_r131 43 0 2 :=
  (runV hP R_r131 c_w156.down (by decide) (by decide))

noncomputable def F_r132 : List (ℕ × ℕ) := F_r129 ++ [(41, 3)]
noncomputable def I_r132 : List (ℕ × ℕ) := mch I_r129 41 3
private theorem R_r132 : VR F_r132 I_r132 := vr_d R_r129 pq41 (by decide +kernel) (by decide) rfl
private def c_w157 : PLift (GW 2 F_r132 43 0 I_r132 [] = true) := ⟨by decide +kernel⟩
private lemma n129 (hP : PatsOK PATS) : Ext F_r132 43 0 2 :=
  (runV hP R_r132 c_w157.down (by decide) (by decide))

noncomputable def F_r133 : List (ℕ × ℕ) := F_r129 ++ [(41, 4)]
noncomputable def I_r133 : List (ℕ × ℕ) := mch I_r129 41 4
private theorem R_r133 : VR F_r133 I_r133 := vr_d R_r129 pq41 (by decide +kernel) (by decide) rfl
private def c_w158 : PLift (GW 2 F_r133 43 0 I_r133 [] = true) := ⟨by decide +kernel⟩
private lemma n130 (hP : PatsOK PATS) : Ext F_r133 43 0 2 :=
  (runV hP R_r133 c_w158.down (by decide) (by decide))

noncomputable def F_r134 : List (ℕ × ℕ) := F_r129 ++ [(41, 5)]
noncomputable def I_r134 : List (ℕ × ℕ) := mch I_r129 41 5
private theorem R_r134 : VR F_r134 I_r134 := vr_d R_r129 pq41 (by decide +kernel) (by decide) rfl
private def c_w159 : PLift (GW 2 F_r134 43 0 I_r134 [] = true) := ⟨by decide +kernel⟩
private lemma n131 (hP : PatsOK PATS) : Ext F_r134 43 0 2 :=
  (runV hP R_r134 c_w159.down (by decide) (by decide))

private def c_w160 : PLift (GW 3 F_r129 43 0 I_r129 [] = true) := ⟨by decide +kernel⟩
private lemma n132 (hP : PatsOK PATS) : Ext F_r129 39 0 3 :=
  (ext_split (runV hP R_r129 c_w154.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r129) (p := 41) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r129) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n127 hP, n128 hP, n129 hP, n130 hP, n131 hP]) (by decide)) (runV hP R_r129 c_w160.down (by decide) (by decide))))

noncomputable def F_r135 : List (ℕ × ℕ) := F_r128 ++ [(37, 2)]
noncomputable def I_r135 : List (ℕ × ℕ) := mch I_r128 37 2
private theorem R_r135 : VR F_r135 I_r135 := vr_d R_r128 pq37 (by decide +kernel) (by decide) rfl
private def c_w161 : PLift (GW 3 F_r135 39 0 I_r135 [] = true) := ⟨by decide +kernel⟩
private lemma n133 (hP : PatsOK PATS) : Ext F_r135 39 0 3 :=
  (runV hP R_r135 c_w161.down (by decide) (by decide))

noncomputable def F_r136 : List (ℕ × ℕ) := F_r128 ++ [(37, 3)]
noncomputable def I_r136 : List (ℕ × ℕ) := mch I_r128 37 3
private theorem R_r136 : VR F_r136 I_r136 := vr_d R_r128 pq37 (by decide +kernel) (by decide) rfl
private def c_w162 : PLift (GW 3 F_r136 39 0 I_r136 [] = true) := ⟨by decide +kernel⟩
private lemma n134 (hP : PatsOK PATS) : Ext F_r136 39 0 3 :=
  (runV hP R_r136 c_w162.down (by decide) (by decide))

noncomputable def F_r137 : List (ℕ × ℕ) := F_r128 ++ [(37, 4)]
noncomputable def I_r137 : List (ℕ × ℕ) := mch I_r128 37 4
private theorem R_r137 : VR F_r137 I_r137 := vr_d R_r128 pq37 (by decide +kernel) (by decide) rfl
private def c_w163 : PLift (GW 3 F_r137 39 0 I_r137 [] = true) := ⟨by decide +kernel⟩
private lemma n135 (hP : PatsOK PATS) : Ext F_r137 39 0 3 :=
  (runV hP R_r137 c_w163.down (by decide) (by decide))

noncomputable def F_r138 : List (ℕ × ℕ) := F_r128 ++ [(37, 5)]
noncomputable def I_r138 : List (ℕ × ℕ) := mch I_r128 37 5
private theorem R_r138 : VR F_r138 I_r138 := vr_d R_r128 pq37 (by decide +kernel) (by decide) rfl
private def c_w164 : PLift (GW 3 F_r138 39 0 I_r138 [] = true) := ⟨by decide +kernel⟩
private lemma n136 (hP : PatsOK PATS) : Ext F_r138 39 0 3 :=
  (runV hP R_r138 c_w164.down (by decide) (by decide))

private def c_w165 : PLift (GW 4 F_r128 39 41 I_r128 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r139 : List (ℕ × ℕ) := F_r128 ++ [(41, 1)]
noncomputable def I_r139 : List (ℕ × ℕ) := mch I_r128 41 1
private theorem R_r139 : VR F_r139 I_r139 := vr_d R_r128 pq41 (by decide +kernel) (by decide) rfl
private def c_w166 : PLift (GW 3 F_r139 43 47 I_r139 [] = true) := ⟨by decide +kernel⟩
private def c_w167 : PLift (GW 3 F_r139 47 0 I_r139 [] = true) := ⟨by decide +kernel⟩
private lemma n137 (hP : PatsOK PATS) : Ext F_r139 43 0 3 :=
  (ext_split (runV hP R_r139 c_w166.down (by decide) (by decide)) (runV hP R_r139 c_w167.down (by decide) (by decide)))

noncomputable def F_r140 : List (ℕ × ℕ) := F_r128 ++ [(41, 2)]
noncomputable def I_r140 : List (ℕ × ℕ) := mch I_r128 41 2
private theorem R_r140 : VR F_r140 I_r140 := vr_d R_r128 pq41 (by decide +kernel) (by decide) rfl
private def c_w168 : PLift (GW 3 F_r140 43 59 I_r140 [] = true) := ⟨by decide +kernel⟩
private def c_w169 : PLift (GW 3 F_r140 59 0 I_r140 [] = true) := ⟨by decide +kernel⟩
private lemma n138 (hP : PatsOK PATS) : Ext F_r140 43 0 3 :=
  (ext_split (runV hP R_r140 c_w168.down (by decide) (by decide)) (runV hP R_r140 c_w169.down (by decide) (by decide)))

noncomputable def F_r141 : List (ℕ × ℕ) := F_r128 ++ [(41, 3)]
noncomputable def I_r141 : List (ℕ × ℕ) := mch I_r128 41 3
private theorem R_r141 : VR F_r141 I_r141 := vr_d R_r128 pq41 (by decide +kernel) (by decide) rfl
private def c_w170 : PLift (GW 3 F_r141 43 0 I_r141 [] = true) := ⟨by decide +kernel⟩
private lemma n139 (hP : PatsOK PATS) : Ext F_r141 43 0 3 :=
  (runV hP R_r141 c_w170.down (by decide) (by decide))

noncomputable def F_r142 : List (ℕ × ℕ) := F_r128 ++ [(41, 4)]
noncomputable def I_r142 : List (ℕ × ℕ) := mch I_r128 41 4
private theorem R_r142 : VR F_r142 I_r142 := vr_d R_r128 pq41 (by decide +kernel) (by decide) rfl
private def c_w171 : PLift (GW 3 F_r142 43 0 I_r142 [] = true) := ⟨by decide +kernel⟩
private lemma n140 (hP : PatsOK PATS) : Ext F_r142 43 0 3 :=
  (runV hP R_r142 c_w171.down (by decide) (by decide))

noncomputable def F_r143 : List (ℕ × ℕ) := F_r128 ++ [(41, 5)]
noncomputable def I_r143 : List (ℕ × ℕ) := mch I_r128 41 5
private theorem R_r143 : VR F_r143 I_r143 := vr_d R_r128 pq41 (by decide +kernel) (by decide) rfl
private def c_w172 : PLift (GW 3 F_r143 43 0 I_r143 [] = true) := ⟨by decide +kernel⟩
private lemma n141 (hP : PatsOK PATS) : Ext F_r143 43 0 3 :=
  (runV hP R_r143 c_w172.down (by decide) (by decide))

noncomputable def F_r144 : List (ℕ × ℕ) := F_r128 ++ [(43, 1)]
noncomputable def I_r144 : List (ℕ × ℕ) := mch I_r128 43 1
private theorem R_r144 : VR F_r144 I_r144 := vr_d R_r128 pq43 (by decide +kernel) (by decide) rfl
private def c_w173 : PLift (GW 3 F_r144 45 0 I_r144 [] = true) := ⟨by decide +kernel⟩
private lemma n142 (hP : PatsOK PATS) : Ext F_r144 45 0 3 :=
  (runV hP R_r144 c_w173.down (by decide) (by decide))

noncomputable def F_r145 : List (ℕ × ℕ) := F_r128 ++ [(43, 2)]
noncomputable def I_r145 : List (ℕ × ℕ) := mch I_r128 43 2
private theorem R_r145 : VR F_r145 I_r145 := vr_d R_r128 pq43 (by decide +kernel) (by decide) rfl
private def c_w174 : PLift (GW 3 F_r145 45 0 I_r145 [] = true) := ⟨by decide +kernel⟩
private lemma n143 (hP : PatsOK PATS) : Ext F_r145 45 0 3 :=
  (runV hP R_r145 c_w174.down (by decide) (by decide))

noncomputable def F_r146 : List (ℕ × ℕ) := F_r128 ++ [(43, 3)]
noncomputable def I_r146 : List (ℕ × ℕ) := mch I_r128 43 3
private theorem R_r146 : VR F_r146 I_r146 := vr_d R_r128 pq43 (by decide +kernel) (by decide) rfl
private def c_w175 : PLift (GW 3 F_r146 45 0 I_r146 [] = true) := ⟨by decide +kernel⟩
private lemma n144 (hP : PatsOK PATS) : Ext F_r146 45 0 3 :=
  (runV hP R_r146 c_w175.down (by decide) (by decide))

noncomputable def F_r147 : List (ℕ × ℕ) := F_r128 ++ [(43, 4)]
noncomputable def I_r147 : List (ℕ × ℕ) := mch I_r128 43 4
private theorem R_r147 : VR F_r147 I_r147 := vr_d R_r128 pq43 (by decide +kernel) (by decide) rfl
private def c_w176 : PLift (GW 3 F_r147 45 0 I_r147 [] = true) := ⟨by decide +kernel⟩
private lemma n145 (hP : PatsOK PATS) : Ext F_r147 45 0 3 :=
  (runV hP R_r147 c_w176.down (by decide) (by decide))

noncomputable def F_r148 : List (ℕ × ℕ) := F_r128 ++ [(43, 5)]
noncomputable def I_r148 : List (ℕ × ℕ) := mch I_r128 43 5
private theorem R_r148 : VR F_r148 I_r148 := vr_d R_r128 pq43 (by decide +kernel) (by decide) rfl
private def c_w177 : PLift (GW 3 F_r148 45 0 I_r148 [] = true) := ⟨by decide +kernel⟩
private lemma n146 (hP : PatsOK PATS) : Ext F_r148 45 0 3 :=
  (runV hP R_r148 c_w177.down (by decide) (by decide))

private def c_w178 : PLift (GW 4 F_r128 45 0 I_r128 [] = true) := ⟨by decide +kernel⟩
private lemma n147 (hP : PatsOK PATS) : Ext F_r128 33 0 4 :=
  (ext_split (ext_split (runV hP R_r128 c_w153.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r128) (p := 37) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r128) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n132 hP, n133 hP, n134 hP, n135 hP, n136 hP]) (by decide)) (runV hP R_r128 c_w165.down (by decide) (by decide)))) (ext_split (ext_peel (fs := F_r128) (p := 41) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r128) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n137 hP, n138 hP, n139 hP, n140 hP, n141 hP]) (by decide)) (ext_split (ext_peel (fs := F_r128) (p := 43) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r128) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n142 hP, n143 hP, n144 hP, n145 hP, n146 hP]) (by decide)) (runV hP R_r128 c_w178.down (by decide) (by decide)))))

noncomputable def F_r149 : List (ℕ × ℕ) := F_r127 ++ [(31, 2)]
noncomputable def I_r149 : List (ℕ × ℕ) := mch I_r127 31 2
private theorem R_r149 : VR F_r149 I_r149 := vr_d V_r127 pq31 (by decide +kernel) (by decide) rfl
private def c_w179 : PLift (GW 4 F_r149 33 37 I_r149 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r150 : List (ℕ × ℕ) := F_r149 ++ [(37, 1)]
noncomputable def I_r150 : List (ℕ × ℕ) := mch I_r149 37 1
private theorem R_r150 : VR F_r150 I_r150 := vr_d R_r149 pq37 (by decide +kernel) (by decide) rfl
private def c_w180 : PLift (GW 3 F_r150 39 0 I_r150 [] = true) := ⟨by decide +kernel⟩
private lemma n148 (hP : PatsOK PATS) : Ext F_r150 39 0 3 :=
  (runV hP R_r150 c_w180.down (by decide) (by decide))

noncomputable def F_r151 : List (ℕ × ℕ) := F_r149 ++ [(37, 2)]
noncomputable def I_r151 : List (ℕ × ℕ) := mch I_r149 37 2
private theorem R_r151 : VR F_r151 I_r151 := vr_d R_r149 pq37 (by decide +kernel) (by decide) rfl
private def c_w181 : PLift (GW 3 F_r151 39 0 I_r151 [] = true) := ⟨by decide +kernel⟩
private lemma n149 (hP : PatsOK PATS) : Ext F_r151 39 0 3 :=
  (runV hP R_r151 c_w181.down (by decide) (by decide))

noncomputable def F_r152 : List (ℕ × ℕ) := F_r149 ++ [(37, 3)]
noncomputable def I_r152 : List (ℕ × ℕ) := mch I_r149 37 3
private theorem R_r152 : VR F_r152 I_r152 := vr_d R_r149 pq37 (by decide +kernel) (by decide) rfl
private def c_w182 : PLift (GW 3 F_r152 39 0 I_r152 [] = true) := ⟨by decide +kernel⟩
private lemma n150 (hP : PatsOK PATS) : Ext F_r152 39 0 3 :=
  (runV hP R_r152 c_w182.down (by decide) (by decide))

noncomputable def F_r153 : List (ℕ × ℕ) := F_r149 ++ [(37, 4)]
noncomputable def I_r153 : List (ℕ × ℕ) := mch I_r149 37 4
private theorem R_r153 : VR F_r153 I_r153 := vr_d R_r149 pq37 (by decide +kernel) (by decide) rfl
private def c_w183 : PLift (GW 3 F_r153 39 0 I_r153 [] = true) := ⟨by decide +kernel⟩
private lemma n151 (hP : PatsOK PATS) : Ext F_r153 39 0 3 :=
  (runV hP R_r153 c_w183.down (by decide) (by decide))

private def c_w184 : PLift (GW 4 F_r149 39 41 I_r149 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r154 : List (ℕ × ℕ) := F_r149 ++ [(41, 1)]
noncomputable def I_r154 : List (ℕ × ℕ) := mch I_r149 41 1
private theorem R_r154 : VR F_r154 I_r154 := vr_d R_r149 pq41 (by decide +kernel) (by decide) rfl
private def c_w185 : PLift (GW 3 F_r154 43 53 I_r154 [] = true) := ⟨by decide +kernel⟩
private def c_w186 : PLift (GW 3 F_r154 53 0 I_r154 [] = true) := ⟨by decide +kernel⟩
private lemma n152 (hP : PatsOK PATS) : Ext F_r154 43 0 3 :=
  (ext_split (runV hP R_r154 c_w185.down (by decide) (by decide)) (runV hP R_r154 c_w186.down (by decide) (by decide)))

noncomputable def F_r155 : List (ℕ × ℕ) := F_r149 ++ [(41, 2)]
noncomputable def I_r155 : List (ℕ × ℕ) := mch I_r149 41 2
private theorem R_r155 : VR F_r155 I_r155 := vr_d R_r149 pq41 (by decide +kernel) (by decide) rfl
private def c_w187 : PLift (GW 3 F_r155 43 0 I_r155 [] = true) := ⟨by decide +kernel⟩
private lemma n153 (hP : PatsOK PATS) : Ext F_r155 43 0 3 :=
  (runV hP R_r155 c_w187.down (by decide) (by decide))

noncomputable def F_r156 : List (ℕ × ℕ) := F_r149 ++ [(41, 3)]
noncomputable def I_r156 : List (ℕ × ℕ) := mch I_r149 41 3
private theorem R_r156 : VR F_r156 I_r156 := vr_d R_r149 pq41 (by decide +kernel) (by decide) rfl
private def c_w188 : PLift (GW 3 F_r156 43 0 I_r156 [] = true) := ⟨by decide +kernel⟩
private lemma n154 (hP : PatsOK PATS) : Ext F_r156 43 0 3 :=
  (runV hP R_r156 c_w188.down (by decide) (by decide))

noncomputable def F_r157 : List (ℕ × ℕ) := F_r149 ++ [(41, 4)]
noncomputable def I_r157 : List (ℕ × ℕ) := mch I_r149 41 4
private theorem R_r157 : VR F_r157 I_r157 := vr_d R_r149 pq41 (by decide +kernel) (by decide) rfl
private def c_w189 : PLift (GW 3 F_r157 43 0 I_r157 [] = true) := ⟨by decide +kernel⟩
private lemma n155 (hP : PatsOK PATS) : Ext F_r157 43 0 3 :=
  (runV hP R_r157 c_w189.down (by decide) (by decide))

noncomputable def F_r158 : List (ℕ × ℕ) := F_r149 ++ [(43, 1)]
noncomputable def I_r158 : List (ℕ × ℕ) := mch I_r149 43 1
private theorem R_r158 : VR F_r158 I_r158 := vr_d R_r149 pq43 (by decide +kernel) (by decide) rfl
private def c_w190 : PLift (GW 3 F_r158 45 0 I_r158 [] = true) := ⟨by decide +kernel⟩
private lemma n156 (hP : PatsOK PATS) : Ext F_r158 45 0 3 :=
  (runV hP R_r158 c_w190.down (by decide) (by decide))

noncomputable def F_r159 : List (ℕ × ℕ) := F_r149 ++ [(43, 2)]
noncomputable def I_r159 : List (ℕ × ℕ) := mch I_r149 43 2
private theorem R_r159 : VR F_r159 I_r159 := vr_d R_r149 pq43 (by decide +kernel) (by decide) rfl
private def c_w191 : PLift (GW 3 F_r159 45 0 I_r159 [] = true) := ⟨by decide +kernel⟩
private lemma n157 (hP : PatsOK PATS) : Ext F_r159 45 0 3 :=
  (runV hP R_r159 c_w191.down (by decide) (by decide))

noncomputable def F_r160 : List (ℕ × ℕ) := F_r149 ++ [(43, 3)]
noncomputable def I_r160 : List (ℕ × ℕ) := mch I_r149 43 3
private theorem R_r160 : VR F_r160 I_r160 := vr_d R_r149 pq43 (by decide +kernel) (by decide) rfl
private def c_w192 : PLift (GW 3 F_r160 45 0 I_r160 [] = true) := ⟨by decide +kernel⟩
private lemma n158 (hP : PatsOK PATS) : Ext F_r160 45 0 3 :=
  (runV hP R_r160 c_w192.down (by decide) (by decide))

noncomputable def F_r161 : List (ℕ × ℕ) := F_r149 ++ [(43, 4)]
noncomputable def I_r161 : List (ℕ × ℕ) := mch I_r149 43 4
private theorem R_r161 : VR F_r161 I_r161 := vr_d R_r149 pq43 (by decide +kernel) (by decide) rfl
private def c_w193 : PLift (GW 3 F_r161 45 0 I_r161 [] = true) := ⟨by decide +kernel⟩
private lemma n159 (hP : PatsOK PATS) : Ext F_r161 45 0 3 :=
  (runV hP R_r161 c_w193.down (by decide) (by decide))

private def c_w194 : PLift (GW 4 F_r149 45 0 I_r149 [] = true) := ⟨by decide +kernel⟩
private lemma n160 (hP : PatsOK PATS) : Ext F_r149 33 0 4 :=
  (ext_split (ext_split (runV hP R_r149 c_w179.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r149) (p := 37) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r149) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n148 hP, n149 hP, n150 hP, n151 hP]) (by decide)) (runV hP R_r149 c_w184.down (by decide) (by decide)))) (ext_split (ext_peel (fs := F_r149) (p := 41) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r149) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n152 hP, n153 hP, n154 hP, n155 hP]) (by decide)) (ext_split (ext_peel (fs := F_r149) (p := 43) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r149) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n156 hP, n157 hP, n158 hP, n159 hP]) (by decide)) (runV hP R_r149 c_w194.down (by decide) (by decide)))))

noncomputable def F_r162 : List (ℕ × ℕ) := F_r127 ++ [(31, 3)]
noncomputable def I_r162 : List (ℕ × ℕ) := mch I_r127 31 3
private theorem R_r162 : VR F_r162 I_r162 := vr_d V_r127 pq31 (by decide +kernel) (by decide) rfl
private def c_w195 : PLift (GW 4 F_r162 33 37 I_r162 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r163 : List (ℕ × ℕ) := F_r162 ++ [(37, 1)]
noncomputable def I_r163 : List (ℕ × ℕ) := mch I_r162 37 1
private theorem R_r163 : VR F_r163 I_r163 := vr_d R_r162 pq37 (by decide +kernel) (by decide) rfl
private def c_w196 : PLift (GW 3 F_r163 39 0 I_r163 [] = true) := ⟨by decide +kernel⟩
private lemma n161 (hP : PatsOK PATS) : Ext F_r163 39 0 3 :=
  (runV hP R_r163 c_w196.down (by decide) (by decide))

noncomputable def F_r164 : List (ℕ × ℕ) := F_r162 ++ [(37, 2)]
noncomputable def I_r164 : List (ℕ × ℕ) := mch I_r162 37 2
private theorem R_r164 : VR F_r164 I_r164 := vr_d R_r162 pq37 (by decide +kernel) (by decide) rfl
private def c_w197 : PLift (GW 3 F_r164 39 0 I_r164 [] = true) := ⟨by decide +kernel⟩
private lemma n162 (hP : PatsOK PATS) : Ext F_r164 39 0 3 :=
  (runV hP R_r164 c_w197.down (by decide) (by decide))

noncomputable def F_r165 : List (ℕ × ℕ) := F_r162 ++ [(37, 3)]
noncomputable def I_r165 : List (ℕ × ℕ) := mch I_r162 37 3
private theorem R_r165 : VR F_r165 I_r165 := vr_d R_r162 pq37 (by decide +kernel) (by decide) rfl
private def c_w198 : PLift (GW 3 F_r165 39 0 I_r165 [] = true) := ⟨by decide +kernel⟩
private lemma n163 (hP : PatsOK PATS) : Ext F_r165 39 0 3 :=
  (runV hP R_r165 c_w198.down (by decide) (by decide))

private def c_w199 : PLift (GW 4 F_r162 39 41 I_r162 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r166 : List (ℕ × ℕ) := F_r162 ++ [(41, 1)]
noncomputable def I_r166 : List (ℕ × ℕ) := mch I_r162 41 1
private theorem R_r166 : VR F_r166 I_r166 := vr_d R_r162 pq41 (by decide +kernel) (by decide) rfl
private def c_w200 : PLift (GW 3 F_r166 43 0 I_r166 [] = true) := ⟨by decide +kernel⟩
private lemma n164 (hP : PatsOK PATS) : Ext F_r166 43 0 3 :=
  (runV hP R_r166 c_w200.down (by decide) (by decide))

noncomputable def F_r167 : List (ℕ × ℕ) := F_r162 ++ [(41, 2)]
noncomputable def I_r167 : List (ℕ × ℕ) := mch I_r162 41 2
private theorem R_r167 : VR F_r167 I_r167 := vr_d R_r162 pq41 (by decide +kernel) (by decide) rfl
private def c_w201 : PLift (GW 3 F_r167 43 0 I_r167 [] = true) := ⟨by decide +kernel⟩
private lemma n165 (hP : PatsOK PATS) : Ext F_r167 43 0 3 :=
  (runV hP R_r167 c_w201.down (by decide) (by decide))

noncomputable def F_r168 : List (ℕ × ℕ) := F_r162 ++ [(41, 3)]
noncomputable def I_r168 : List (ℕ × ℕ) := mch I_r162 41 3
private theorem R_r168 : VR F_r168 I_r168 := vr_d R_r162 pq41 (by decide +kernel) (by decide) rfl
private def c_w202 : PLift (GW 3 F_r168 43 0 I_r168 [] = true) := ⟨by decide +kernel⟩
private lemma n166 (hP : PatsOK PATS) : Ext F_r168 43 0 3 :=
  (runV hP R_r168 c_w202.down (by decide) (by decide))

private def c_w203 : PLift (GW 4 F_r162 43 0 I_r162 [] = true) := ⟨by decide +kernel⟩
private lemma n167 (hP : PatsOK PATS) : Ext F_r162 33 0 4 :=
  (ext_split (ext_split (runV hP R_r162 c_w195.down (by decide) (by decide)) (ext_peel (fs := F_r162) (p := 37) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r162) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n161 hP, n162 hP, n163 hP]) (by decide))) (ext_split (runV hP R_r162 c_w199.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r162) (p := 41) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r162) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n164 hP, n165 hP, n166 hP]) (by decide)) (runV hP R_r162 c_w203.down (by decide) (by decide)))))

noncomputable def F_r169 : List (ℕ × ℕ) := F_r127 ++ [(31, 4)]
noncomputable def I_r169 : List (ℕ × ℕ) := mch I_r127 31 4
private theorem R_r169 : VR F_r169 I_r169 := vr_d V_r127 pq31 (by decide +kernel) (by decide) rfl
private def c_w204 : PLift (GW 4 F_r169 33 41 I_r169 [] = true) := ⟨by decide +kernel⟩
private def c_w205 : PLift (GW 4 F_r169 41 43 I_r169 [] = true) := ⟨by decide +kernel⟩
private def c_w206 : PLift (GW 4 F_r169 43 0 I_r169 [] = true) := ⟨by decide +kernel⟩
private lemma n168 (hP : PatsOK PATS) : Ext F_r169 33 0 4 :=
  (ext_split (runV hP R_r169 c_w204.down (by decide) (by decide)) (ext_split (runV hP R_r169 c_w205.down (by decide) (by decide)) (runV hP R_r169 c_w206.down (by decide) (by decide))))

noncomputable def F_r170 : List (ℕ × ℕ) := F_r127 ++ [(31, 5)]
noncomputable def I_r170 : List (ℕ × ℕ) := mch I_r127 31 5
private theorem R_r170 : VR F_r170 I_r170 := vr_d V_r127 pq31 (by decide +kernel) (by decide) rfl
private def c_w207 : PLift (GW 4 F_r170 33 0 I_r170 [] = true) := ⟨by decide +kernel⟩
private lemma n169 (hP : PatsOK PATS) : Ext F_r170 33 0 4 :=
  (runV hP R_r170 c_w207.down (by decide) (by decide))

private def c_w208 : PLift (GW 5 F_r127 33 0 I_r127 [] = true) := ⟨by decide +kernel⟩
private lemma n170 (hP : PatsOK PATS) : Ext F_r127 31 0 5 :=
  (ext_split (ext_peel (fs := F_r127) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r127) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n147 hP, n160 hP, n167 hP, n168 hP, n169 hP]) (by decide)) (runV hP V_r127 c_w208.down (by decide) (by decide)))

private def F_r171 : List (ℕ × ℕ) := [(3, 1), (7, 5), (11, 1), (17, 1)]
private def I_r171 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 8), (10, 12), (14, 15), (17, 22), (24, 25), (27, 29), (31, 7512554), (7512556, 7512558), (7512560, 7512561), (7512563, 7512568), (7512570, 7512571), (7512573, 7512575), (7512577, 7512578), (7512581, 7512582), (7512584, 7512585), (9428727, 9428728), (9428730, 9428731), (9428734, 9428735), (9428737, 9428739), (9428741, 9428742), (9428744, 9428749), (9428751, 9428752), (9428754, 9428756), (9428758, 16941281), (16941283, 16941285), (16941287, 16941288), (16941290, 16941295), (16941297, 16941298), (16941300, 16941302), (16941304, 16941305), (16941308, 16941309), (16941311, 16941312)]
private def K_r171_0 : PLift (subsetSumIvs ((divsS F_r171).drop 0) = I_r171) := ⟨by decide +kernel⟩
private def W_r171 : PLift (RootT F_r171 F_r171 = true) := ⟨by decide +kernel⟩
private theorem V_r171 : VR F_r171 I_r171 := vr_chunk K_r171_0.down W_r171.down
noncomputable def F_r172 : List (ℕ × ℕ) := F_r171 ++ [(31, 1)]
noncomputable def I_r172 : List (ℕ × ℕ) := mch I_r171 31 1
private theorem R_r172 : VR F_r172 I_r172 := vr_d V_r171 pq31 (by decide +kernel) (by decide) rfl
private def c_w209 : PLift (GW 4 F_r172 33 37 I_r172 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r173 : List (ℕ × ℕ) := F_r172 ++ [(37, 1)]
noncomputable def I_r173 : List (ℕ × ℕ) := mch I_r172 37 1
private theorem R_r173 : VR F_r173 I_r173 := vr_d R_r172 pq37 (by decide +kernel) (by decide) rfl
private def c_w210 : PLift (GW 3 F_r173 39 0 I_r173 [] = true) := ⟨by decide +kernel⟩
private lemma n171 (hP : PatsOK PATS) : Ext F_r173 39 0 3 :=
  (runV hP R_r173 c_w210.down (by decide) (by decide))

noncomputable def F_r174 : List (ℕ × ℕ) := F_r172 ++ [(37, 2)]
noncomputable def I_r174 : List (ℕ × ℕ) := mch I_r172 37 2
private theorem R_r174 : VR F_r174 I_r174 := vr_d R_r172 pq37 (by decide +kernel) (by decide) rfl
private def c_w211 : PLift (GW 3 F_r174 39 0 I_r174 [[2567, 3146, 2257, 1769, 1191, 294, 108, 2]] = true) := ⟨by decide +kernel⟩
private lemma n172 (hP : PatsOK PATS) : Ext F_r174 39 0 3 :=
  (runV hP R_r174 c_w211.down (by decide) (by decide))

noncomputable def F_r175 : List (ℕ × ℕ) := F_r172 ++ [(37, 3)]
noncomputable def I_r175 : List (ℕ × ℕ) := mch I_r172 37 3
private theorem R_r175 : VR F_r175 I_r175 := vr_d R_r172 pq37 (by decide +kernel) (by decide) rfl
private def c_w212 : PLift (GW 3 F_r175 39 0 I_r175 [] = true) := ⟨by decide +kernel⟩
private lemma n173 (hP : PatsOK PATS) : Ext F_r175 39 0 3 :=
  (runV hP R_r175 c_w212.down (by decide) (by decide))

noncomputable def F_r176 : List (ℕ × ℕ) := F_r172 ++ [(37, 4)]
noncomputable def I_r176 : List (ℕ × ℕ) := mch I_r172 37 4
private theorem R_r176 : VR F_r176 I_r176 := vr_d R_r172 pq37 (by decide +kernel) (by decide) rfl
private def c_w213 : PLift (GW 3 F_r176 39 0 I_r176 [] = true) := ⟨by decide +kernel⟩
private lemma n174 (hP : PatsOK PATS) : Ext F_r176 39 0 3 :=
  (runV hP R_r176 c_w213.down (by decide) (by decide))

private def c_w214 : PLift (GW 4 F_r172 39 41 I_r172 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r177 : List (ℕ × ℕ) := F_r172 ++ [(41, 1)]
noncomputable def I_r177 : List (ℕ × ℕ) := mch I_r172 41 1
private theorem R_r177 : VR F_r177 I_r177 := vr_d R_r172 pq41 (by decide +kernel) (by decide) rfl
private def c_w215 : PLift (GW 3 F_r177 43 47 I_r177 [] = true) := ⟨by decide +kernel⟩
private def c_w216 : PLift (GW 3 F_r177 47 0 I_r177 [] = true) := ⟨by decide +kernel⟩
private lemma n175 (hP : PatsOK PATS) : Ext F_r177 43 0 3 :=
  (ext_split (runV hP R_r177 c_w215.down (by decide) (by decide)) (runV hP R_r177 c_w216.down (by decide) (by decide)))

noncomputable def F_r178 : List (ℕ × ℕ) := F_r172 ++ [(41, 2)]
noncomputable def I_r178 : List (ℕ × ℕ) := mch I_r172 41 2
private theorem R_r178 : VR F_r178 I_r178 := vr_d R_r172 pq41 (by decide +kernel) (by decide) rfl
private def c_w217 : PLift (GW 3 F_r178 43 0 I_r178 [] = true) := ⟨by decide +kernel⟩
private lemma n176 (hP : PatsOK PATS) : Ext F_r178 43 0 3 :=
  (runV hP R_r178 c_w217.down (by decide) (by decide))

noncomputable def F_r179 : List (ℕ × ℕ) := F_r172 ++ [(41, 3)]
noncomputable def I_r179 : List (ℕ × ℕ) := mch I_r172 41 3
private theorem R_r179 : VR F_r179 I_r179 := vr_d R_r172 pq41 (by decide +kernel) (by decide) rfl
private def c_w218 : PLift (GW 3 F_r179 43 0 I_r179 [] = true) := ⟨by decide +kernel⟩
private lemma n177 (hP : PatsOK PATS) : Ext F_r179 43 0 3 :=
  (runV hP R_r179 c_w218.down (by decide) (by decide))

noncomputable def F_r180 : List (ℕ × ℕ) := F_r172 ++ [(41, 4)]
noncomputable def I_r180 : List (ℕ × ℕ) := mch I_r172 41 4
private theorem R_r180 : VR F_r180 I_r180 := vr_d R_r172 pq41 (by decide +kernel) (by decide) rfl
private def c_w219 : PLift (GW 3 F_r180 43 0 I_r180 [] = true) := ⟨by decide +kernel⟩
private lemma n178 (hP : PatsOK PATS) : Ext F_r180 43 0 3 :=
  (runV hP R_r180 c_w219.down (by decide) (by decide))

noncomputable def F_r181 : List (ℕ × ℕ) := F_r172 ++ [(43, 1)]
noncomputable def I_r181 : List (ℕ × ℕ) := mch I_r172 43 1
private theorem R_r181 : VR F_r181 I_r181 := vr_d R_r172 pq43 (by decide +kernel) (by decide) rfl
private def c_w220 : PLift (GW 3 F_r181 45 0 I_r181 [] = true) := ⟨by decide +kernel⟩
private lemma n179 (hP : PatsOK PATS) : Ext F_r181 45 0 3 :=
  (runV hP R_r181 c_w220.down (by decide) (by decide))

noncomputable def F_r182 : List (ℕ × ℕ) := F_r172 ++ [(43, 2)]
noncomputable def I_r182 : List (ℕ × ℕ) := mch I_r172 43 2
private theorem R_r182 : VR F_r182 I_r182 := vr_d R_r172 pq43 (by decide +kernel) (by decide) rfl
private def c_w221 : PLift (GW 3 F_r182 45 0 I_r182 [] = true) := ⟨by decide +kernel⟩
private lemma n180 (hP : PatsOK PATS) : Ext F_r182 45 0 3 :=
  (runV hP R_r182 c_w221.down (by decide) (by decide))

noncomputable def F_r183 : List (ℕ × ℕ) := F_r172 ++ [(43, 3)]
noncomputable def I_r183 : List (ℕ × ℕ) := mch I_r172 43 3
private theorem R_r183 : VR F_r183 I_r183 := vr_d R_r172 pq43 (by decide +kernel) (by decide) rfl
private def c_w222 : PLift (GW 3 F_r183 45 0 I_r183 [] = true) := ⟨by decide +kernel⟩
private lemma n181 (hP : PatsOK PATS) : Ext F_r183 45 0 3 :=
  (runV hP R_r183 c_w222.down (by decide) (by decide))

noncomputable def F_r184 : List (ℕ × ℕ) := F_r172 ++ [(43, 4)]
noncomputable def I_r184 : List (ℕ × ℕ) := mch I_r172 43 4
private theorem R_r184 : VR F_r184 I_r184 := vr_d R_r172 pq43 (by decide +kernel) (by decide) rfl
private def c_w223 : PLift (GW 3 F_r184 45 0 I_r184 [] = true) := ⟨by decide +kernel⟩
private lemma n182 (hP : PatsOK PATS) : Ext F_r184 45 0 3 :=
  (runV hP R_r184 c_w223.down (by decide) (by decide))

private def c_w224 : PLift (GW 4 F_r172 45 0 I_r172 [] = true) := ⟨by decide +kernel⟩
private lemma n183 (hP : PatsOK PATS) : Ext F_r172 33 0 4 :=
  (ext_split (ext_split (runV hP R_r172 c_w209.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r172) (p := 37) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r172) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n171 hP, n172 hP, n173 hP, n174 hP]) (by decide)) (runV hP R_r172 c_w214.down (by decide) (by decide)))) (ext_split (ext_peel (fs := F_r172) (p := 41) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r172) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n175 hP, n176 hP, n177 hP, n178 hP]) (by decide)) (ext_split (ext_peel (fs := F_r172) (p := 43) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r172) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n179 hP, n180 hP, n181 hP, n182 hP]) (by decide)) (runV hP R_r172 c_w224.down (by decide) (by decide)))))

noncomputable def F_r185 : List (ℕ × ℕ) := F_r171 ++ [(31, 2)]
noncomputable def I_r185 : List (ℕ × ℕ) := mch I_r171 31 2
private theorem R_r185 : VR F_r185 I_r185 := vr_d V_r171 pq31 (by decide +kernel) (by decide) rfl
private def c_w225 : PLift (GW 4 F_r185 33 37 I_r185 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r186 : List (ℕ × ℕ) := F_r185 ++ [(37, 1)]
noncomputable def I_r186 : List (ℕ × ℕ) := mch I_r185 37 1
private theorem R_r186 : VR F_r186 I_r186 := vr_d R_r185 pq37 (by decide +kernel) (by decide) rfl
private def c_w226 : PLift (GW 3 F_r186 39 0 I_r186 [] = true) := ⟨by decide +kernel⟩
private lemma n184 (hP : PatsOK PATS) : Ext F_r186 39 0 3 :=
  (runV hP R_r186 c_w226.down (by decide) (by decide))

noncomputable def F_r187 : List (ℕ × ℕ) := F_r185 ++ [(37, 2)]
noncomputable def I_r187 : List (ℕ × ℕ) := mch I_r185 37 2
private theorem R_r187 : VR F_r187 I_r187 := vr_d R_r185 pq37 (by decide +kernel) (by decide) rfl
private def c_w227 : PLift (GW 3 F_r187 39 0 I_r187 [] = true) := ⟨by decide +kernel⟩
private lemma n185 (hP : PatsOK PATS) : Ext F_r187 39 0 3 :=
  (runV hP R_r187 c_w227.down (by decide) (by decide))

noncomputable def F_r188 : List (ℕ × ℕ) := F_r185 ++ [(37, 3)]
noncomputable def I_r188 : List (ℕ × ℕ) := mch I_r185 37 3
private theorem R_r188 : VR F_r188 I_r188 := vr_d R_r185 pq37 (by decide +kernel) (by decide) rfl
private def c_w228 : PLift (GW 3 F_r188 39 0 I_r188 [] = true) := ⟨by decide +kernel⟩
private lemma n186 (hP : PatsOK PATS) : Ext F_r188 39 0 3 :=
  (runV hP R_r188 c_w228.down (by decide) (by decide))

private def c_w229 : PLift (GW 4 F_r185 39 41 I_r185 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r189 : List (ℕ × ℕ) := F_r185 ++ [(41, 1)]
noncomputable def I_r189 : List (ℕ × ℕ) := mch I_r185 41 1
private theorem R_r189 : VR F_r189 I_r189 := vr_d R_r185 pq41 (by decide +kernel) (by decide) rfl
private def c_w230 : PLift (GW 3 F_r189 43 0 I_r189 [] = true) := ⟨by decide +kernel⟩
private lemma n187 (hP : PatsOK PATS) : Ext F_r189 43 0 3 :=
  (runV hP R_r189 c_w230.down (by decide) (by decide))

noncomputable def F_r190 : List (ℕ × ℕ) := F_r185 ++ [(41, 2)]
noncomputable def I_r190 : List (ℕ × ℕ) := mch I_r185 41 2
private theorem R_r190 : VR F_r190 I_r190 := vr_d R_r185 pq41 (by decide +kernel) (by decide) rfl
private def c_w231 : PLift (GW 3 F_r190 43 0 I_r190 [] = true) := ⟨by decide +kernel⟩
private lemma n188 (hP : PatsOK PATS) : Ext F_r190 43 0 3 :=
  (runV hP R_r190 c_w231.down (by decide) (by decide))

noncomputable def F_r191 : List (ℕ × ℕ) := F_r185 ++ [(41, 3)]
noncomputable def I_r191 : List (ℕ × ℕ) := mch I_r185 41 3
private theorem R_r191 : VR F_r191 I_r191 := vr_d R_r185 pq41 (by decide +kernel) (by decide) rfl
private def c_w232 : PLift (GW 3 F_r191 43 0 I_r191 [] = true) := ⟨by decide +kernel⟩
private lemma n189 (hP : PatsOK PATS) : Ext F_r191 43 0 3 :=
  (runV hP R_r191 c_w232.down (by decide) (by decide))

private def c_w233 : PLift (GW 4 F_r185 43 49 I_r185 [] = true) := ⟨by decide +kernel⟩
private def c_w234 : PLift (GW 4 F_r185 49 0 I_r185 [] = true) := ⟨by decide +kernel⟩
private lemma n190 (hP : PatsOK PATS) : Ext F_r185 33 0 4 :=
  (ext_split (ext_split (runV hP R_r185 c_w225.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r185) (p := 37) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r185) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n184 hP, n185 hP, n186 hP]) (by decide)) (runV hP R_r185 c_w229.down (by decide) (by decide)))) (ext_split (ext_peel (fs := F_r185) (p := 41) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r185) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n187 hP, n188 hP, n189 hP]) (by decide)) (ext_split (runV hP R_r185 c_w233.down (by decide) (by decide)) (runV hP R_r185 c_w234.down (by decide) (by decide)))))

noncomputable def F_r192 : List (ℕ × ℕ) := F_r171 ++ [(31, 3)]
noncomputable def I_r192 : List (ℕ × ℕ) := mch I_r171 31 3
private theorem R_r192 : VR F_r192 I_r192 := vr_d V_r171 pq31 (by decide +kernel) (by decide) rfl
private def c_w235 : PLift (GW 4 F_r192 33 41 I_r192 [] = true) := ⟨by decide +kernel⟩
private def c_w236 : PLift (GW 4 F_r192 41 43 I_r192 [] = true) := ⟨by decide +kernel⟩
private def c_w237 : PLift (GW 4 F_r192 43 0 I_r192 [] = true) := ⟨by decide +kernel⟩
private lemma n191 (hP : PatsOK PATS) : Ext F_r192 33 0 4 :=
  (ext_split (runV hP R_r192 c_w235.down (by decide) (by decide)) (ext_split (runV hP R_r192 c_w236.down (by decide) (by decide)) (runV hP R_r192 c_w237.down (by decide) (by decide))))

noncomputable def F_r193 : List (ℕ × ℕ) := F_r171 ++ [(31, 4)]
noncomputable def I_r193 : List (ℕ × ℕ) := mch I_r171 31 4
private theorem R_r193 : VR F_r193 I_r193 := vr_d V_r171 pq31 (by decide +kernel) (by decide) rfl
private def c_w238 : PLift (GW 4 F_r193 33 0 I_r193 [] = true) := ⟨by decide +kernel⟩
private lemma n192 (hP : PatsOK PATS) : Ext F_r193 33 0 4 :=
  (runV hP R_r193 c_w238.down (by decide) (by decide))

noncomputable def F_r194 : List (ℕ × ℕ) := F_r171 ++ [(31, 5)]
noncomputable def I_r194 : List (ℕ × ℕ) := mch I_r171 31 5
private theorem R_r194 : VR F_r194 I_r194 := vr_d V_r171 pq31 (by decide +kernel) (by decide) rfl
private def c_w239 : PLift (GW 4 F_r194 33 0 I_r194 [] = true) := ⟨by decide +kernel⟩
private lemma n193 (hP : PatsOK PATS) : Ext F_r194 33 0 4 :=
  (runV hP R_r194 c_w239.down (by decide) (by decide))

private def c_w240 : PLift (GW 5 F_r171 33 0 I_r171 [] = true) := ⟨by decide +kernel⟩
private lemma n194 (hP : PatsOK PATS) : Ext F_r171 31 0 5 :=
  (ext_split (ext_peel (fs := F_r171) (p := 31) (E := 5) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r171) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n183 hP, n190 hP, n191 hP, n192 hP, n193 hP]) (by decide)) (runV hP V_r171 c_w240.down (by decide) (by decide)))

private def F_r195 : List (ℕ × ℕ) := [(3, 1), (7, 6), (11, 1), (17, 1)]
private def I_r195 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 8), (10, 12), (14, 15), (17, 22), (24, 25), (27, 29), (31, 52588928), (52588930, 52588932), (52588934, 52588935), (52588937, 52588942), (52588944, 52588945), (52588947, 52588949), (52588951, 52588952), (52588955, 52588956), (52588958, 52588959), (66001089, 66001090), (66001092, 66001093), (66001096, 66001097), (66001099, 66001101), (66001103, 66001104), (66001106, 66001111), (66001113, 66001114), (66001116, 66001118), (66001120, 118590017), (118590019, 118590021), (118590023, 118590024), (118590026, 118590031), (118590033, 118590034), (118590036, 118590038), (118590040, 118590041), (118590044, 118590045), (118590047, 118590048)]
private def K_r195_0 : PLift (subsetSumIvs ((divsS F_r195).drop 0) = I_r195) := ⟨by decide +kernel⟩
private def W_r195 : PLift (RootT F_r195 F_r195 = true) := ⟨by decide +kernel⟩
private theorem V_r195 : VR F_r195 I_r195 := vr_chunk K_r195_0.down W_r195.down
noncomputable def F_r196 : List (ℕ × ℕ) := F_r195 ++ [(31, 1)]
noncomputable def I_r196 : List (ℕ × ℕ) := mch I_r195 31 1
private theorem R_r196 : VR F_r196 I_r196 := vr_d V_r195 pq31 (by decide +kernel) (by decide) rfl
private def c_w241 : PLift (GW 4 F_r196 33 37 I_r196 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r197 : List (ℕ × ℕ) := F_r196 ++ [(37, 1)]
noncomputable def I_r197 : List (ℕ × ℕ) := mch I_r196 37 1
private theorem R_r197 : VR F_r197 I_r197 := vr_d R_r196 pq37 (by decide +kernel) (by decide) rfl
private def c_w242 : PLift (GW 3 F_r197 39 0 I_r197 [] = true) := ⟨by decide +kernel⟩
private lemma n195 (hP : PatsOK PATS) : Ext F_r197 39 0 3 :=
  (runV hP R_r197 c_w242.down (by decide) (by decide))

noncomputable def F_r198 : List (ℕ × ℕ) := F_r196 ++ [(37, 2)]
noncomputable def I_r198 : List (ℕ × ℕ) := mch I_r196 37 2
private theorem R_r198 : VR F_r198 I_r198 := vr_d R_r196 pq37 (by decide +kernel) (by decide) rfl
private def c_w243 : PLift (GW 3 F_r198 39 0 I_r198 [] = true) := ⟨by decide +kernel⟩
private lemma n196 (hP : PatsOK PATS) : Ext F_r198 39 0 3 :=
  (runV hP R_r198 c_w243.down (by decide) (by decide))

noncomputable def F_r199 : List (ℕ × ℕ) := F_r196 ++ [(37, 3)]
noncomputable def I_r199 : List (ℕ × ℕ) := mch I_r196 37 3
private theorem R_r199 : VR F_r199 I_r199 := vr_d R_r196 pq37 (by decide +kernel) (by decide) rfl
private def c_w244 : PLift (GW 3 F_r199 39 0 I_r199 [] = true) := ⟨by decide +kernel⟩
private lemma n197 (hP : PatsOK PATS) : Ext F_r199 39 0 3 :=
  (runV hP R_r199 c_w244.down (by decide) (by decide))

noncomputable def F_r200 : List (ℕ × ℕ) := F_r196 ++ [(37, 4)]
noncomputable def I_r200 : List (ℕ × ℕ) := mch I_r196 37 4
private theorem R_r200 : VR F_r200 I_r200 := vr_d R_r196 pq37 (by decide +kernel) (by decide) rfl
private def c_w245 : PLift (GW 3 F_r200 39 0 I_r200 [] = true) := ⟨by decide +kernel⟩
private lemma n198 (hP : PatsOK PATS) : Ext F_r200 39 0 3 :=
  (runV hP R_r200 c_w245.down (by decide) (by decide))

private def c_w246 : PLift (GW 4 F_r196 39 41 I_r196 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r201 : List (ℕ × ℕ) := F_r196 ++ [(41, 1)]
noncomputable def I_r201 : List (ℕ × ℕ) := mch I_r196 41 1
private theorem R_r201 : VR F_r201 I_r201 := vr_d R_r196 pq41 (by decide +kernel) (by decide) rfl
private def c_w247 : PLift (GW 3 F_r201 43 0 I_r201 [] = true) := ⟨by decide +kernel⟩
private lemma n199 (hP : PatsOK PATS) : Ext F_r201 43 0 3 :=
  (runV hP R_r201 c_w247.down (by decide) (by decide))

noncomputable def F_r202 : List (ℕ × ℕ) := F_r196 ++ [(41, 2)]
noncomputable def I_r202 : List (ℕ × ℕ) := mch I_r196 41 2
private theorem R_r202 : VR F_r202 I_r202 := vr_d R_r196 pq41 (by decide +kernel) (by decide) rfl
private def c_w248 : PLift (GW 3 F_r202 43 0 I_r202 [] = true) := ⟨by decide +kernel⟩
private lemma n200 (hP : PatsOK PATS) : Ext F_r202 43 0 3 :=
  (runV hP R_r202 c_w248.down (by decide) (by decide))

noncomputable def F_r203 : List (ℕ × ℕ) := F_r196 ++ [(41, 3)]
noncomputable def I_r203 : List (ℕ × ℕ) := mch I_r196 41 3
private theorem R_r203 : VR F_r203 I_r203 := vr_d R_r196 pq41 (by decide +kernel) (by decide) rfl
private def c_w249 : PLift (GW 3 F_r203 43 0 I_r203 [] = true) := ⟨by decide +kernel⟩
private lemma n201 (hP : PatsOK PATS) : Ext F_r203 43 0 3 :=
  (runV hP R_r203 c_w249.down (by decide) (by decide))

noncomputable def F_r204 : List (ℕ × ℕ) := F_r196 ++ [(41, 4)]
noncomputable def I_r204 : List (ℕ × ℕ) := mch I_r196 41 4
private theorem R_r204 : VR F_r204 I_r204 := vr_d R_r196 pq41 (by decide +kernel) (by decide) rfl
private def c_w250 : PLift (GW 3 F_r204 43 0 I_r204 [] = true) := ⟨by decide +kernel⟩
private lemma n202 (hP : PatsOK PATS) : Ext F_r204 43 0 3 :=
  (runV hP R_r204 c_w250.down (by decide) (by decide))

private def c_w251 : PLift (GW 4 F_r196 43 0 I_r196 [] = true) := ⟨by decide +kernel⟩
private lemma n203 (hP : PatsOK PATS) : Ext F_r196 33 0 4 :=
  (ext_split (ext_split (runV hP R_r196 c_w241.down (by decide) (by decide)) (ext_peel (fs := F_r196) (p := 37) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r196) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n195 hP, n196 hP, n197 hP, n198 hP]) (by decide))) (ext_split (runV hP R_r196 c_w246.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r196) (p := 41) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r196) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n199 hP, n200 hP, n201 hP, n202 hP]) (by decide)) (runV hP R_r196 c_w251.down (by decide) (by decide)))))

noncomputable def F_r205 : List (ℕ × ℕ) := F_r195 ++ [(31, 2)]
noncomputable def I_r205 : List (ℕ × ℕ) := mch I_r195 31 2
private theorem R_r205 : VR F_r205 I_r205 := vr_d V_r195 pq31 (by decide +kernel) (by decide) rfl
private def c_w252 : PLift (GW 4 F_r205 33 37 I_r205 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r206 : List (ℕ × ℕ) := F_r205 ++ [(37, 1)]
noncomputable def I_r206 : List (ℕ × ℕ) := mch I_r205 37 1
private theorem R_r206 : VR F_r206 I_r206 := vr_d R_r205 pq37 (by decide +kernel) (by decide) rfl
private def c_w253 : PLift (GW 3 F_r206 39 0 I_r206 [] = true) := ⟨by decide +kernel⟩
private lemma n204 (hP : PatsOK PATS) : Ext F_r206 39 0 3 :=
  (runV hP R_r206 c_w253.down (by decide) (by decide))

noncomputable def F_r207 : List (ℕ × ℕ) := F_r205 ++ [(37, 2)]
noncomputable def I_r207 : List (ℕ × ℕ) := mch I_r205 37 2
private theorem R_r207 : VR F_r207 I_r207 := vr_d R_r205 pq37 (by decide +kernel) (by decide) rfl
private def c_w254 : PLift (GW 3 F_r207 39 0 I_r207 [] = true) := ⟨by decide +kernel⟩
private lemma n205 (hP : PatsOK PATS) : Ext F_r207 39 0 3 :=
  (runV hP R_r207 c_w254.down (by decide) (by decide))

noncomputable def F_r208 : List (ℕ × ℕ) := F_r205 ++ [(37, 3)]
noncomputable def I_r208 : List (ℕ × ℕ) := mch I_r205 37 3
private theorem R_r208 : VR F_r208 I_r208 := vr_d R_r205 pq37 (by decide +kernel) (by decide) rfl
private def c_w255 : PLift (GW 3 F_r208 39 0 I_r208 [] = true) := ⟨by decide +kernel⟩
private lemma n206 (hP : PatsOK PATS) : Ext F_r208 39 0 3 :=
  (runV hP R_r208 c_w255.down (by decide) (by decide))

private def c_w256 : PLift (GW 4 F_r205 39 41 I_r205 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r209 : List (ℕ × ℕ) := F_r205 ++ [(41, 1)]
noncomputable def I_r209 : List (ℕ × ℕ) := mch I_r205 41 1
private theorem R_r209 : VR F_r209 I_r209 := vr_d R_r205 pq41 (by decide +kernel) (by decide) rfl
private def c_w257 : PLift (GW 3 F_r209 43 0 I_r209 [] = true) := ⟨by decide +kernel⟩
private lemma n207 (hP : PatsOK PATS) : Ext F_r209 43 0 3 :=
  (runV hP R_r209 c_w257.down (by decide) (by decide))

noncomputable def F_r210 : List (ℕ × ℕ) := F_r205 ++ [(41, 2)]
noncomputable def I_r210 : List (ℕ × ℕ) := mch I_r205 41 2
private theorem R_r210 : VR F_r210 I_r210 := vr_d R_r205 pq41 (by decide +kernel) (by decide) rfl
private def c_w258 : PLift (GW 3 F_r210 43 0 I_r210 [] = true) := ⟨by decide +kernel⟩
private lemma n208 (hP : PatsOK PATS) : Ext F_r210 43 0 3 :=
  (runV hP R_r210 c_w258.down (by decide) (by decide))

noncomputable def F_r211 : List (ℕ × ℕ) := F_r205 ++ [(41, 3)]
noncomputable def I_r211 : List (ℕ × ℕ) := mch I_r205 41 3
private theorem R_r211 : VR F_r211 I_r211 := vr_d R_r205 pq41 (by decide +kernel) (by decide) rfl
private def c_w259 : PLift (GW 3 F_r211 43 0 I_r211 [] = true) := ⟨by decide +kernel⟩
private lemma n209 (hP : PatsOK PATS) : Ext F_r211 43 0 3 :=
  (runV hP R_r211 c_w259.down (by decide) (by decide))

private def c_w260 : PLift (GW 4 F_r205 43 0 I_r205 [] = true) := ⟨by decide +kernel⟩
private lemma n210 (hP : PatsOK PATS) : Ext F_r205 33 0 4 :=
  (ext_split (ext_split (runV hP R_r205 c_w252.down (by decide) (by decide)) (ext_peel (fs := F_r205) (p := 37) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r205) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n204 hP, n205 hP, n206 hP]) (by decide))) (ext_split (runV hP R_r205 c_w256.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r205) (p := 41) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r205) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n207 hP, n208 hP, n209 hP]) (by decide)) (runV hP R_r205 c_w260.down (by decide) (by decide)))))

noncomputable def F_r212 : List (ℕ × ℕ) := F_r195 ++ [(31, 3)]
noncomputable def I_r212 : List (ℕ × ℕ) := mch I_r195 31 3
private theorem R_r212 : VR F_r212 I_r212 := vr_d V_r195 pq31 (by decide +kernel) (by decide) rfl
private def c_w261 : PLift (GW 4 F_r212 33 41 I_r212 [] = true) := ⟨by decide +kernel⟩
private def c_w262 : PLift (GW 4 F_r212 41 43 I_r212 [] = true) := ⟨by decide +kernel⟩
private def c_w263 : PLift (GW 4 F_r212 43 0 I_r212 [] = true) := ⟨by decide +kernel⟩
private lemma n211 (hP : PatsOK PATS) : Ext F_r212 33 0 4 :=
  (ext_split (runV hP R_r212 c_w261.down (by decide) (by decide)) (ext_split (runV hP R_r212 c_w262.down (by decide) (by decide)) (runV hP R_r212 c_w263.down (by decide) (by decide))))

noncomputable def F_r213 : List (ℕ × ℕ) := F_r195 ++ [(31, 4)]
noncomputable def I_r213 : List (ℕ × ℕ) := mch I_r195 31 4
private theorem R_r213 : VR F_r213 I_r213 := vr_d V_r195 pq31 (by decide +kernel) (by decide) rfl
private def c_w264 : PLift (GW 4 F_r213 33 0 I_r213 [] = true) := ⟨by decide +kernel⟩
private lemma n212 (hP : PatsOK PATS) : Ext F_r213 33 0 4 :=
  (runV hP R_r213 c_w264.down (by decide) (by decide))

private def c_w265 : PLift (GW 5 F_r195 33 0 I_r195 [] = true) := ⟨by decide +kernel⟩
private lemma n213 (hP : PatsOK PATS) : Ext F_r195 31 0 5 :=
  (ext_split (ext_peel (fs := F_r195) (p := 31) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r195) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n203 hP, n210 hP, n211 hP, n212 hP]) (by decide)) (runV hP V_r195 c_w265.down (by decide) (by decide)))

private def F_r214 : List (ℕ × ℕ) := [(3, 1), (7, 7), (11, 1), (17, 1)]
private def I_r214 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 8), (10, 12), (14, 15), (17, 22), (24, 25), (27, 29), (31, 368123546), (368123548, 368123550), (368123552, 368123553), (368123555, 368123560), (368123562, 368123563), (368123565, 368123567), (368123569, 368123570), (368123573, 368123574), (368123576, 368123577), (462007623, 462007624), (462007626, 462007627), (462007630, 462007631), (462007633, 462007635), (462007637, 462007638), (462007640, 462007645), (462007647, 462007648), (462007650, 462007652), (462007654, 830131169), (830131171, 830131173), (830131175, 830131176), (830131178, 830131183), (830131185, 830131186), (830131188, 830131190), (830131192, 830131193), (830131196, 830131197), (830131199, 830131200)]
private def K_r214_0 : PLift (subsetSumIvs ((divsS F_r214).drop 0) = I_r214) := ⟨by decide +kernel⟩
private def W_r214 : PLift (RootT F_r214 F_r214 = true) := ⟨by decide +kernel⟩
private theorem V_r214 : VR F_r214 I_r214 := vr_chunk K_r214_0.down W_r214.down
noncomputable def F_r215 : List (ℕ × ℕ) := F_r214 ++ [(31, 1)]
noncomputable def I_r215 : List (ℕ × ℕ) := mch I_r214 31 1
private theorem R_r215 : VR F_r215 I_r215 := vr_d V_r214 pq31 (by decide +kernel) (by decide) rfl
private def c_w266 : PLift (GW 4 F_r215 33 37 I_r215 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r216 : List (ℕ × ℕ) := F_r215 ++ [(37, 1)]
noncomputable def I_r216 : List (ℕ × ℕ) := mch I_r215 37 1
private theorem R_r216 : VR F_r216 I_r216 := vr_d R_r215 pq37 (by decide +kernel) (by decide) rfl
private def c_w267 : PLift (GW 3 F_r216 39 0 I_r216 [] = true) := ⟨by decide +kernel⟩
private lemma n214 (hP : PatsOK PATS) : Ext F_r216 39 0 3 :=
  (runV hP R_r216 c_w267.down (by decide) (by decide))

noncomputable def F_r217 : List (ℕ × ℕ) := F_r215 ++ [(37, 2)]
noncomputable def I_r217 : List (ℕ × ℕ) := mch I_r215 37 2
private theorem R_r217 : VR F_r217 I_r217 := vr_d R_r215 pq37 (by decide +kernel) (by decide) rfl
private def c_w268 : PLift (GW 3 F_r217 39 0 I_r217 [] = true) := ⟨by decide +kernel⟩
private lemma n215 (hP : PatsOK PATS) : Ext F_r217 39 0 3 :=
  (runV hP R_r217 c_w268.down (by decide) (by decide))

noncomputable def F_r218 : List (ℕ × ℕ) := F_r215 ++ [(37, 3)]
noncomputable def I_r218 : List (ℕ × ℕ) := mch I_r215 37 3
private theorem R_r218 : VR F_r218 I_r218 := vr_d R_r215 pq37 (by decide +kernel) (by decide) rfl
private def c_w269 : PLift (GW 3 F_r218 39 0 I_r218 [] = true) := ⟨by decide +kernel⟩
private lemma n216 (hP : PatsOK PATS) : Ext F_r218 39 0 3 :=
  (runV hP R_r218 c_w269.down (by decide) (by decide))

private def c_w270 : PLift (GW 4 F_r215 39 41 I_r215 [] = true) := ⟨by decide +kernel⟩
noncomputable def F_r219 : List (ℕ × ℕ) := F_r215 ++ [(41, 1)]
noncomputable def I_r219 : List (ℕ × ℕ) := mch I_r215 41 1
private theorem R_r219 : VR F_r219 I_r219 := vr_d R_r215 pq41 (by decide +kernel) (by decide) rfl
private def c_w271 : PLift (GW 3 F_r219 43 0 I_r219 [] = true) := ⟨by decide +kernel⟩
private lemma n217 (hP : PatsOK PATS) : Ext F_r219 43 0 3 :=
  (runV hP R_r219 c_w271.down (by decide) (by decide))

noncomputable def F_r220 : List (ℕ × ℕ) := F_r215 ++ [(41, 2)]
noncomputable def I_r220 : List (ℕ × ℕ) := mch I_r215 41 2
private theorem R_r220 : VR F_r220 I_r220 := vr_d R_r215 pq41 (by decide +kernel) (by decide) rfl
private def c_w272 : PLift (GW 3 F_r220 43 0 I_r220 [] = true) := ⟨by decide +kernel⟩
private lemma n218 (hP : PatsOK PATS) : Ext F_r220 43 0 3 :=
  (runV hP R_r220 c_w272.down (by decide) (by decide))

noncomputable def F_r221 : List (ℕ × ℕ) := F_r215 ++ [(41, 3)]
noncomputable def I_r221 : List (ℕ × ℕ) := mch I_r215 41 3
private theorem R_r221 : VR F_r221 I_r221 := vr_d R_r215 pq41 (by decide +kernel) (by decide) rfl
private def c_w273 : PLift (GW 3 F_r221 43 0 I_r221 [] = true) := ⟨by decide +kernel⟩
private lemma n219 (hP : PatsOK PATS) : Ext F_r221 43 0 3 :=
  (runV hP R_r221 c_w273.down (by decide) (by decide))

private def c_w274 : PLift (GW 4 F_r215 43 0 I_r215 [] = true) := ⟨by decide +kernel⟩
private lemma n220 (hP : PatsOK PATS) : Ext F_r215 33 0 4 :=
  (ext_split (ext_split (runV hP R_r215 c_w266.down (by decide) (by decide)) (ext_peel (fs := F_r215) (p := 37) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r215) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n214 hP, n215 hP, n216 hP]) (by decide))) (ext_split (runV hP R_r215 c_w270.down (by decide) (by decide)) (ext_split (ext_peel (fs := F_r215) (p := 41) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r215) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n217 hP, n218 hP, n219 hP]) (by decide)) (runV hP R_r215 c_w274.down (by decide) (by decide)))))

noncomputable def F_r222 : List (ℕ × ℕ) := F_r214 ++ [(31, 2)]
noncomputable def I_r222 : List (ℕ × ℕ) := mch I_r214 31 2
private theorem R_r222 : VR F_r222 I_r222 := vr_d V_r214 pq31 (by decide +kernel) (by decide) rfl
private def c_w275 : PLift (GW 4 F_r222 33 41 I_r222 [] = true) := ⟨by decide +kernel⟩
private def c_w276 : PLift (GW 4 F_r222 41 43 I_r222 [] = true) := ⟨by decide +kernel⟩
private def c_w277 : PLift (GW 4 F_r222 43 0 I_r222 [] = true) := ⟨by decide +kernel⟩
private lemma n221 (hP : PatsOK PATS) : Ext F_r222 33 0 4 :=
  (ext_split (runV hP R_r222 c_w275.down (by decide) (by decide)) (ext_split (runV hP R_r222 c_w276.down (by decide) (by decide)) (runV hP R_r222 c_w277.down (by decide) (by decide))))

noncomputable def F_r223 : List (ℕ × ℕ) := F_r214 ++ [(31, 3)]
noncomputable def I_r223 : List (ℕ × ℕ) := mch I_r214 31 3
private theorem R_r223 : VR F_r223 I_r223 := vr_d V_r214 pq31 (by decide +kernel) (by decide) rfl
private def c_w278 : PLift (GW 4 F_r223 33 0 I_r223 [] = true) := ⟨by decide +kernel⟩
private lemma n222 (hP : PatsOK PATS) : Ext F_r223 33 0 4 :=
  (runV hP R_r223 c_w278.down (by decide) (by decide))

noncomputable def F_r224 : List (ℕ × ℕ) := F_r214 ++ [(31, 4)]
noncomputable def I_r224 : List (ℕ × ℕ) := mch I_r214 31 4
private theorem R_r224 : VR F_r224 I_r224 := vr_d V_r214 pq31 (by decide +kernel) (by decide) rfl
private def c_w279 : PLift (GW 4 F_r224 33 0 I_r224 [] = true) := ⟨by decide +kernel⟩
private lemma n223 (hP : PatsOK PATS) : Ext F_r224 33 0 4 :=
  (runV hP R_r224 c_w279.down (by decide) (by decide))

private def c_w280 : PLift (GW 5 F_r214 33 0 I_r214 [] = true) := ⟨by decide +kernel⟩
private lemma n224 (hP : PatsOK PATS) : Ext F_r214 31 0 5 :=
  (ext_split (ext_peel (fs := F_r214) (p := 31) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r214) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n220 hP, n221 hP, n222 hP, n223 hP]) (by decide)) (runV hP V_r214 c_w280.down (by decide) (by decide)))

private def F_r225 : List (ℕ × ℕ) := [(3, 1), (7, 8), (11, 1), (17, 1)]
private def I_r225 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 8), (10, 12), (14, 15), (17, 22), (24, 25), (27, 29), (31, 2576865872), (2576865874, 2576865876), (2576865878, 2576865879), (2576865881, 2576865886), (2576865888, 2576865889), (2576865891, 2576865893), (2576865895, 2576865896), (2576865899, 2576865900), (2576865902, 2576865903), (3234053361, 3234053362), (3234053364, 3234053365), (3234053368, 3234053369), (3234053371, 3234053373), (3234053375, 3234053376), (3234053378, 3234053383), (3234053385, 3234053386), (3234053388, 3234053390), (3234053392, 5810919233), (5810919235, 5810919237), (5810919239, 5810919240), (5810919242, 5810919247), (5810919249, 5810919250), (5810919252, 5810919254), (5810919256, 5810919257), (5810919260, 5810919261), (5810919263, 5810919264)]
private def K_r225_0 : PLift (subsetSumIvs ((divsS F_r225).drop 0) = I_r225) := ⟨by decide +kernel⟩
private def W_r225 : PLift (RootT F_r225 F_r225 = true) := ⟨by decide +kernel⟩
private theorem V_r225 : VR F_r225 I_r225 := vr_chunk K_r225_0.down W_r225.down
noncomputable def F_r226 : List (ℕ × ℕ) := F_r225 ++ [(31, 1)]
noncomputable def I_r226 : List (ℕ × ℕ) := mch I_r225 31 1
private theorem R_r226 : VR F_r226 I_r226 := vr_d V_r225 pq31 (by decide +kernel) (by decide) rfl
private def c_w281 : PLift (GW 4 F_r226 33 41 I_r226 [] = true) := ⟨by decide +kernel⟩
private def c_w282 : PLift (GW 4 F_r226 41 43 I_r226 [] = true) := ⟨by decide +kernel⟩
private def c_w283 : PLift (GW 4 F_r226 43 0 I_r226 [] = true) := ⟨by decide +kernel⟩
private lemma n225 (hP : PatsOK PATS) : Ext F_r226 33 0 4 :=
  (ext_split (runV hP R_r226 c_w281.down (by decide) (by decide)) (ext_split (runV hP R_r226 c_w282.down (by decide) (by decide)) (runV hP R_r226 c_w283.down (by decide) (by decide))))

noncomputable def F_r227 : List (ℕ × ℕ) := F_r225 ++ [(31, 2)]
noncomputable def I_r227 : List (ℕ × ℕ) := mch I_r225 31 2
private theorem R_r227 : VR F_r227 I_r227 := vr_d V_r225 pq31 (by decide +kernel) (by decide) rfl
private def c_w284 : PLift (GW 4 F_r227 33 41 I_r227 [] = true) := ⟨by decide +kernel⟩
private def c_w285 : PLift (GW 4 F_r227 41 0 I_r227 [] = true) := ⟨by decide +kernel⟩
private lemma n226 (hP : PatsOK PATS) : Ext F_r227 33 0 4 :=
  (ext_split (runV hP R_r227 c_w284.down (by decide) (by decide)) (runV hP R_r227 c_w285.down (by decide) (by decide)))

noncomputable def F_r228 : List (ℕ × ℕ) := F_r225 ++ [(31, 3)]
noncomputable def I_r228 : List (ℕ × ℕ) := mch I_r225 31 3
private theorem R_r228 : VR F_r228 I_r228 := vr_d V_r225 pq31 (by decide +kernel) (by decide) rfl
private def c_w286 : PLift (GW 4 F_r228 33 0 I_r228 [] = true) := ⟨by decide +kernel⟩
private lemma n227 (hP : PatsOK PATS) : Ext F_r228 33 0 4 :=
  (runV hP R_r228 c_w286.down (by decide) (by decide))

private def c_w287 : PLift (GW 5 F_r225 33 0 I_r225 [] = true) := ⟨by decide +kernel⟩
private lemma n228 (hP : PatsOK PATS) : Ext F_r225 31 0 5 :=
  (ext_split (ext_peel (fs := F_r225) (p := 31) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r225) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n225 hP, n226 hP, n227 hP]) (by decide)) (runV hP V_r225 c_w287.down (by decide) (by decide)))

private def F_r229 : List (ℕ × ℕ) := [(3, 1), (7, 9), (11, 1), (17, 1)]
private def I_r229 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 8), (10, 12), (14, 15), (17, 22), (24, 25), (27, 29), (31, 18038062154), (18038062156, 18038062158), (18038062160, 18038062161), (18038062163, 18038062168), (18038062170, 18038062171), (18038062173, 18038062175), (18038062177, 18038062178), (18038062181, 18038062182), (18038062184, 18038062185), (22638373527, 22638373528), (22638373530, 22638373531), (22638373534, 22638373535), (22638373537, 22638373539), (22638373541, 22638373542), (22638373544, 22638373549), (22638373551, 22638373552), (22638373554, 22638373556), (22638373558, 40676435681), (40676435683, 40676435685), (40676435687, 40676435688), (40676435690, 40676435695), (40676435697, 40676435698), (40676435700, 40676435702), (40676435704, 40676435705), (40676435708, 40676435709), (40676435711, 40676435712)]
private def K_r229_0 : PLift (subsetSumIvs ((divsS F_r229).drop 0) = I_r229) := ⟨by decide +kernel⟩
private def W_r229 : PLift (RootT F_r229 F_r229 = true) := ⟨by decide +kernel⟩
private theorem V_r229 : VR F_r229 I_r229 := vr_chunk K_r229_0.down W_r229.down
noncomputable def F_r230 : List (ℕ × ℕ) := F_r229 ++ [(31, 1)]
noncomputable def I_r230 : List (ℕ × ℕ) := mch I_r229 31 1
private theorem R_r230 : VR F_r230 I_r230 := vr_d V_r229 pq31 (by decide +kernel) (by decide) rfl
private def c_w288 : PLift (GW 4 F_r230 33 41 I_r230 [] = true) := ⟨by decide +kernel⟩
private def c_w289 : PLift (GW 4 F_r230 41 43 I_r230 [] = true) := ⟨by decide +kernel⟩
private def c_w290 : PLift (GW 4 F_r230 43 0 I_r230 [] = true) := ⟨by decide +kernel⟩
private lemma n229 (hP : PatsOK PATS) : Ext F_r230 33 0 4 :=
  (ext_split (runV hP R_r230 c_w288.down (by decide) (by decide)) (ext_split (runV hP R_r230 c_w289.down (by decide) (by decide)) (runV hP R_r230 c_w290.down (by decide) (by decide))))

noncomputable def F_r231 : List (ℕ × ℕ) := F_r229 ++ [(31, 2)]
noncomputable def I_r231 : List (ℕ × ℕ) := mch I_r229 31 2
private theorem R_r231 : VR F_r231 I_r231 := vr_d V_r229 pq31 (by decide +kernel) (by decide) rfl
private def c_w291 : PLift (GW 4 F_r231 33 0 I_r231 [] = true) := ⟨by decide +kernel⟩
private lemma n230 (hP : PatsOK PATS) : Ext F_r231 33 0 4 :=
  (runV hP R_r231 c_w291.down (by decide) (by decide))

noncomputable def F_r232 : List (ℕ × ℕ) := F_r229 ++ [(31, 3)]
noncomputable def I_r232 : List (ℕ × ℕ) := mch I_r229 31 3
private theorem R_r232 : VR F_r232 I_r232 := vr_d V_r229 pq31 (by decide +kernel) (by decide) rfl
private def c_w292 : PLift (GW 4 F_r232 33 0 I_r232 [] = true) := ⟨by decide +kernel⟩
private lemma n231 (hP : PatsOK PATS) : Ext F_r232 33 0 4 :=
  (runV hP R_r232 c_w292.down (by decide) (by decide))

private def c_w293 : PLift (GW 5 F_r229 33 0 I_r229 [] = true) := ⟨by decide +kernel⟩
private lemma n232 (hP : PatsOK PATS) : Ext F_r229 31 0 5 :=
  (ext_split (ext_peel (fs := F_r229) (p := 31) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r229) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n229 hP, n230 hP, n231 hP]) (by decide)) (runV hP V_r229 c_w293.down (by decide) (by decide)))

private def F_r233 : List (ℕ × ℕ) := [(3, 1), (7, 10), (11, 1), (17, 1)]
private def I_r233 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 8), (10, 12), (14, 15), (17, 22), (24, 25), (27, 29), (31, 126266436128), (126266436130, 126266436132), (126266436134, 126266436135), (126266436137, 126266436142), (126266436144, 126266436145), (126266436147, 126266436149), (126266436151, 126266436152), (126266436155, 126266436156), (126266436158, 126266436159), (158468614689, 158468614690), (158468614692, 158468614693), (158468614696, 158468614697), (158468614699, 158468614701), (158468614703, 158468614704), (158468614706, 158468614711), (158468614713, 158468614714), (158468614716, 158468614718), (158468614720, 284735050817), (284735050819, 284735050821), (284735050823, 284735050824), (284735050826, 284735050831), (284735050833, 284735050834), (284735050836, 284735050838), (284735050840, 284735050841), (284735050844, 284735050845), (284735050847, 284735050848)]
private def K_r233_0 : PLift (subsetSumIvs ((divsS F_r233).drop 0) = I_r233) := ⟨by decide +kernel⟩
private def W_r233 : PLift (RootT F_r233 F_r233 = true) := ⟨by decide +kernel⟩
private theorem V_r233 : VR F_r233 I_r233 := vr_chunk K_r233_0.down W_r233.down
noncomputable def F_r234 : List (ℕ × ℕ) := F_r233 ++ [(31, 1)]
noncomputable def I_r234 : List (ℕ × ℕ) := mch I_r233 31 1
private theorem R_r234 : VR F_r234 I_r234 := vr_d V_r233 pq31 (by decide +kernel) (by decide) rfl
private def c_w294 : PLift (GW 4 F_r234 33 0 I_r234 [] = true) := ⟨by decide +kernel⟩
private lemma n233 (hP : PatsOK PATS) : Ext F_r234 33 0 4 :=
  (runV hP R_r234 c_w294.down (by decide) (by decide))

noncomputable def F_r235 : List (ℕ × ℕ) := F_r233 ++ [(31, 2)]
noncomputable def I_r235 : List (ℕ × ℕ) := mch I_r233 31 2
private theorem R_r235 : VR F_r235 I_r235 := vr_d V_r233 pq31 (by decide +kernel) (by decide) rfl
private def c_w295 : PLift (GW 4 F_r235 33 0 I_r235 [] = true) := ⟨by decide +kernel⟩
private lemma n234 (hP : PatsOK PATS) : Ext F_r235 33 0 4 :=
  (runV hP R_r235 c_w295.down (by decide) (by decide))

private def c_w296 : PLift (GW 5 F_r233 33 0 I_r233 [] = true) := ⟨by decide +kernel⟩
private lemma n235 (hP : PatsOK PATS) : Ext F_r233 31 0 5 :=
  (ext_split (ext_peel (fs := F_r233) (p := 31) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r233) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n233 hP, n234 hP]) (by decide)) (runV hP V_r233 c_w296.down (by decide) (by decide)))

private def F_r236 : List (ℕ × ℕ) := [(3, 1), (7, 11), (11, 1), (17, 1)]
private def J_r236_0 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 8), (10, 12), (14, 15), (17, 22), (24, 25), (27, 29), (31, 254792674423), (254792674425, 254792674427), (254792674429, 254792674430), (254792674432, 254792674437), (254792674439, 254792674440), (254792674442, 254792674444), (254792674446, 254792674447), (254792674450, 254792674451), (254792674453, 254792674454)]
private def I_r236 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 8), (10, 12), (14, 15), (17, 22), (24, 25), (27, 29), (31, 883865053946), (883865053948, 883865053950), (883865053952, 883865053953), (883865053955, 883865053960), (883865053962, 883865053963), (883865053965, 883865053967), (883865053969, 883865053970), (883865053973, 883865053974), (883865053976, 883865053977), (1109280302823, 1109280302824), (1109280302826, 1109280302827), (1109280302830, 1109280302831), (1109280302833, 1109280302835), (1109280302837, 1109280302838), (1109280302840, 1109280302845), (1109280302847, 1109280302848), (1109280302850, 1109280302852), (1109280302854, 1993145356769), (1993145356771, 1993145356773), (1993145356775, 1993145356776), (1993145356778, 1993145356783), (1993145356785, 1993145356786), (1993145356788, 1993145356790), (1993145356792, 1993145356793), (1993145356796, 1993145356797), (1993145356799, 1993145356800)]
private def K_r236_0 : PLift (subsetSumIvs ((divsS F_r236).drop 4) = J_r236_0) := ⟨by decide +kernel⟩
private def K_r236_1 : PLift ((((divsS F_r236).drop 0).take 4).foldr (fun x acc => stepIvs acc x) J_r236_0 = I_r236) := ⟨by decide +kernel⟩
private def W_r236 : PLift (RootT F_r236 F_r236 = true) := ⟨by decide +kernel⟩
private theorem V_r236 : VR F_r236 I_r236 := vr_chunk (ss_cut (a := 0) (s := 4) K_r236_0.down K_r236_1.down) W_r236.down
private def c_w297 : PLift (GW 5 F_r236 31 0 I_r236 [] = true) := ⟨by decide +kernel⟩
private lemma n236 (hP : PatsOK PATS) : Ext F_r236 31 0 5 :=
  (runV hP V_r236 c_w297.down (by decide) (by decide))

private def F_r237 : List (ℕ × ℕ) := [(3, 1), (7, 12), (11, 1), (17, 1)]
private def J_r237_0 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 8), (10, 12), (14, 15), (17, 22), (24, 25), (27, 29), (31, 192083169145), (192083169147, 192083169149), (192083169151, 192083169152), (192083169154, 192083169159), (192083169161, 192083169162), (192083169164, 192083169166), (192083169168, 192083169169), (192083169172, 192083169173), (192083169175, 192083169176)]
private def I_r237 : List (ℕ × ℕ) := [(0, 1), (3, 4), (7, 8), (10, 12), (14, 15), (17, 22), (24, 25), (27, 29), (31, 6187055378672), (6187055378674, 6187055378676), (6187055378678, 6187055378679), (6187055378681, 6187055378686), (6187055378688, 6187055378689), (6187055378691, 6187055378693), (6187055378695, 6187055378696), (6187055378699, 6187055378700), (6187055378702, 6187055378703), (7764962119761, 7764962119762), (7764962119764, 7764962119765), (7764962119768, 7764962119769), (7764962119771, 7764962119773), (7764962119775, 7764962119776), (7764962119778, 7764962119783), (7764962119785, 7764962119786), (7764962119788, 7764962119790), (7764962119792, 13952017498433), (13952017498435, 13952017498437), (13952017498439, 13952017498440), (13952017498442, 13952017498447), (13952017498449, 13952017498450), (13952017498452, 13952017498454), (13952017498456, 13952017498457), (13952017498460, 13952017498461), (13952017498463, 13952017498464)]
private def K_r237_0 : PLift (subsetSumIvs ((divsS F_r237).drop 12) = J_r237_0) := ⟨by decide +kernel⟩
private def K_r237_1 : PLift ((((divsS F_r237).drop 0).take 12).foldr (fun x acc => stepIvs acc x) J_r237_0 = I_r237) := ⟨by decide +kernel⟩
private def W_r237 : PLift (RootT F_r237 F_r237 = true) := ⟨by decide +kernel⟩
private theorem V_r237 : VR F_r237 I_r237 := vr_chunk (ss_cut (a := 0) (s := 12) K_r237_0.down K_r237_1.down) W_r237.down
private def c_w298 : PLift (GW 5 F_r237 31 0 I_r237 [] = true) := ⟨by decide +kernel⟩
private lemma n237 (hP : PatsOK PATS) : Ext F_r237 31 0 5 :=
  (runV hP V_r237 c_w298.down (by decide) (by decide))

private lemma link : Facts → Closes [(3, 1, true), (7, 1, false), (11, 1, true), (17, 1, true)] 31 5 (10 ^ 21) := by
  intro hf xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  have hP := hPats hf
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 1 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, ha1, _⟩
  rcases hs2 with ⟨_, rfl, _, he2⟩
  obtain rfl : e2 = 1 := (he2 rfl).symm
  rcases hs3 with ⟨_, rfl, _, he3⟩
  obtain rfl : e3 = 1 := (he3 rfl).symm
  have key : Ext [(3, 1), (7, e1), (11, 1), (17, 1)] 31 0 5 := by
    rcases Nat.lt_or_ge 12 e1 with hk1 | hk1
    · exact ext_kill (l1 := [(3, 1), (7, 13), (11, 1), (17, 1)]) (.cons (fk le_rfl) (.cons (fk (by omega)) (.cons (fk le_rfl) (.cons (fk le_rfl) .nil)))) (by decide +kernel)
    interval_cases e1
    · exact n7 hP
    · exact n78 hP
    · exact n126 hP
    · exact n170 hP
    · exact n194 hP
    · exact n213 hP
    · exact n224 hP
    · exact n228 hP
    · exact n232 hP
    · exact n235 hP
    · exact n236 hP
    · exact n237 hP
  exact key ys (Or.inl rfl) hys hlen hpr hpw hlt hW hD

end Erdos470S205i2x1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := Erdos470S205i2x1.link

