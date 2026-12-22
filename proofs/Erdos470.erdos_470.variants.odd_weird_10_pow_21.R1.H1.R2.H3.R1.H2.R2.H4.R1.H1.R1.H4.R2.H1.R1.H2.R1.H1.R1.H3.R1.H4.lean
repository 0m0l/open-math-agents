import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H3.R1.H4
-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H3.R1.H1.lean (via repo)
-- Credit: @adammcarter and @bdolan02 (Erdos470S173Ln12 framework adapted to the 6 clauses of H4)

/-!
Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H3.R1.H4:
odd weird numbers below 10^21 with prefix 3^2 * 5 * 7 and first new prime/exponent in the six listed clauses.
Adapted from sibling H1 using kernel-checked subset-sum intervals and range-chunked go checks.
-/

namespace Erdos470H4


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




/- ### Part 2a: verified subset-sum interval lists (from the s156 box files of `bdolan02`) -/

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

/- ### Part 2: products over factor lists, the search and its soundness (s165) -/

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

/- ### Part 2c: the last prime in closed form (s169): prune, interval jumps and the exponent walk -/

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

theorem ext_from {fs : List (ℕ × ℕ)} {p s U k E a : ℕ} (hp : 0 < p)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * s ^ k)
    (h : ∀ e, a ≤ e → e ≤ E → Ext (fs ++ [(p, e)]) s U k) :
    ∀ e, a ≤ e → Ext (fs ++ [(p, e)]) s U k := by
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

private def ClosesW (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private lemma linkI {p a s u : ℕ} {ex : Bool}
    (h : ∀ e, a ≤ e → (ex = true → a = e) → Ext ([(3, 2), (5, 1), (7, 1)] ++ [(p, e)]) s u 3) :
    ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (p, a, ex)] s u 3 (10 ^ 21) := by
  intro xs ys hU ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 2 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, _, he1⟩
  obtain rfl : e1 = 1 := (he1 rfl).symm
  rcases hs2 with ⟨_, rfl, _, he2⟩
  obtain rfl : e2 = 1 := (he2 rfl).symm
  rcases hs3 with ⟨_, rfl, ha3, hex3⟩
  exact h e3 ha3 hex3 ys hU hys hlen hpr hpw hlt hW hD

private def insD (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => bif Nat.ble y x then x :: y :: ys else y :: insD x ys

private def divsD (fs : List (ℕ × ℕ)) : List ℕ :=
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (List.range (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

private def RootOK (fs : List (ℕ × ℕ)) (ivs : List (ℕ × ℕ)) : Bool :=
  decide (subsetSumIvs (divsD fs) = ivs) && nodupBool (divsD fs) &&
    (divsD fs).all (fun d => decide (pp fs % d = 0)) && fs.all (fun x => decide (0 < x.2)) && decide (0 < pp fs)

private lemma runD {k : ℕ} {fs : List (ℕ × ℕ)} {ivs : List (ℕ × ℕ)} {s u : ℕ} {ws : List (List ℕ)}
    (hR : RootOK fs ivs = true) (h : (go k fs (pp fs) (ps fs) s u ivs ws).isSome = true)
    (hodd : s % 2 = 1) (h3 : 3 ≤ s) : Ext fs s u k := by
  simp only [RootOK, Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨⟨⟨⟨hI, hdl⟩, hdv⟩, hpos⟩, hN0⟩ := hR
  exact run_sound h hI hdl hdv rfl rfl (fun x hx => by simpa using List.all_eq_true.mp hpos x hx) hodd h3 hN0


private def F_c0_e2 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (229, 2)]
private def I_c0_e2 : List (ℕ × ℕ) := [(0, 1), (3, 16347786), (16347788, 16347789), (16518915, 16518916), (16518918, 32866701), (32866703, 32866704)]
private def V_c0_e2 : PLift (RootOK F_c0_e2 I_c0_e2 = true) := ⟨by decide +kernel⟩
private def w_c0_e2_0 : PLift ((go 3 F_c0_e2 (pp F_c0_e2) (ps F_c0_e2) 231 257 I_c0_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e2_1 : PLift ((go 3 F_c0_e2 (pp F_c0_e2) (ps F_c0_e2) 257 277 I_c0_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e2_2 : PLift ((go 3 F_c0_e2 (pp F_c0_e2) (ps F_c0_e2) 277 307 I_c0_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e2_3 : PLift ((go 3 F_c0_e2 (pp F_c0_e2) (ps F_c0_e2) 307 331 I_c0_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e2_4 : PLift ((go 3 F_c0_e2 (pp F_c0_e2) (ps F_c0_e2) 331 353 I_c0_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e2_5 : PLift ((go 3 F_c0_e2 (pp F_c0_e2) (ps F_c0_e2) 353 379 I_c0_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e2_6 : PLift ((go 3 F_c0_e2 (pp F_c0_e2) (ps F_c0_e2) 379 401 I_c0_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e2_7 : PLift ((go 3 F_c0_e2 (pp F_c0_e2) (ps F_c0_e2) 401 431 I_c0_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e2_8 : PLift ((go 3 F_c0_e2 (pp F_c0_e2) (ps F_c0_e2) 431 449 I_c0_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e2_9 : PLift ((go 3 F_c0_e2 (pp F_c0_e2) (ps F_c0_e2) 449 467 I_c0_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e2_10 : PLift ((go 3 F_c0_e2 (pp F_c0_e2) (ps F_c0_e2) 467 499 I_c0_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e2_11 : PLift ((go 3 F_c0_e2 (pp F_c0_e2) (ps F_c0_e2) 499 523 I_c0_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e2_12 : PLift ((go 3 F_c0_e2 (pp F_c0_e2) (ps F_c0_e2) 523 563 I_c0_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e2_13 : PLift ((go 3 F_c0_e2 (pp F_c0_e2) (ps F_c0_e2) 563 0 I_c0_e2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma ext_c0_e2 : Ext F_c0_e2 231 0 3 := (ext_split (ext_split (ext_split (runD V_c0_e2.down w_c0_e2_0.down (by decide) (by decide)) (ext_split (runD V_c0_e2.down w_c0_e2_1.down (by decide) (by decide)) (runD V_c0_e2.down w_c0_e2_2.down (by decide) (by decide)))) (ext_split (ext_split (runD V_c0_e2.down w_c0_e2_3.down (by decide) (by decide)) (runD V_c0_e2.down w_c0_e2_4.down (by decide) (by decide))) (ext_split (runD V_c0_e2.down w_c0_e2_5.down (by decide) (by decide)) (runD V_c0_e2.down w_c0_e2_6.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c0_e2.down w_c0_e2_7.down (by decide) (by decide)) (ext_split (runD V_c0_e2.down w_c0_e2_8.down (by decide) (by decide)) (runD V_c0_e2.down w_c0_e2_9.down (by decide) (by decide)))) (ext_split (ext_split (runD V_c0_e2.down w_c0_e2_10.down (by decide) (by decide)) (runD V_c0_e2.down w_c0_e2_11.down (by decide) (by decide))) (ext_split (runD V_c0_e2.down w_c0_e2_12.down (by decide) (by decide)) (runD V_c0_e2.down w_c0_e2_13.down (by decide) (by decide))))))
private def F_c0_e3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (229, 3)]
private def I_c0_e3 : List (ℕ × ℕ) := [(0, 1), (3, 3743644302), (3743644304, 3743644305), (3782831535, 3782831536), (3782831538, 7526475837), (7526475839, 7526475840)]
private def V_c0_e3 : PLift (RootOK F_c0_e3 I_c0_e3 = true) := ⟨by decide +kernel⟩
private def w_c0_e3_0 : PLift ((go 3 F_c0_e3 (pp F_c0_e3) (ps F_c0_e3) 231 257 I_c0_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e3_1 : PLift ((go 3 F_c0_e3 (pp F_c0_e3) (ps F_c0_e3) 257 277 I_c0_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e3_2 : PLift ((go 3 F_c0_e3 (pp F_c0_e3) (ps F_c0_e3) 277 307 I_c0_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e3_3 : PLift ((go 3 F_c0_e3 (pp F_c0_e3) (ps F_c0_e3) 307 331 I_c0_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e3_4 : PLift ((go 3 F_c0_e3 (pp F_c0_e3) (ps F_c0_e3) 331 353 I_c0_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e3_5 : PLift ((go 3 F_c0_e3 (pp F_c0_e3) (ps F_c0_e3) 353 379 I_c0_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e3_6 : PLift ((go 3 F_c0_e3 (pp F_c0_e3) (ps F_c0_e3) 379 401 I_c0_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e3_7 : PLift ((go 3 F_c0_e3 (pp F_c0_e3) (ps F_c0_e3) 401 431 I_c0_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e3_8 : PLift ((go 3 F_c0_e3 (pp F_c0_e3) (ps F_c0_e3) 431 449 I_c0_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e3_9 : PLift ((go 3 F_c0_e3 (pp F_c0_e3) (ps F_c0_e3) 449 467 I_c0_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e3_10 : PLift ((go 3 F_c0_e3 (pp F_c0_e3) (ps F_c0_e3) 467 499 I_c0_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e3_11 : PLift ((go 3 F_c0_e3 (pp F_c0_e3) (ps F_c0_e3) 499 523 I_c0_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e3_12 : PLift ((go 3 F_c0_e3 (pp F_c0_e3) (ps F_c0_e3) 523 563 I_c0_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e3_13 : PLift ((go 3 F_c0_e3 (pp F_c0_e3) (ps F_c0_e3) 563 0 I_c0_e3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma ext_c0_e3 : Ext F_c0_e3 231 0 3 := (ext_split (ext_split (ext_split (runD V_c0_e3.down w_c0_e3_0.down (by decide) (by decide)) (ext_split (runD V_c0_e3.down w_c0_e3_1.down (by decide) (by decide)) (runD V_c0_e3.down w_c0_e3_2.down (by decide) (by decide)))) (ext_split (ext_split (runD V_c0_e3.down w_c0_e3_3.down (by decide) (by decide)) (runD V_c0_e3.down w_c0_e3_4.down (by decide) (by decide))) (ext_split (runD V_c0_e3.down w_c0_e3_5.down (by decide) (by decide)) (runD V_c0_e3.down w_c0_e3_6.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c0_e3.down w_c0_e3_7.down (by decide) (by decide)) (ext_split (runD V_c0_e3.down w_c0_e3_8.down (by decide) (by decide)) (runD V_c0_e3.down w_c0_e3_9.down (by decide) (by decide)))) (ext_split (ext_split (runD V_c0_e3.down w_c0_e3_10.down (by decide) (by decide)) (runD V_c0_e3.down w_c0_e3_11.down (by decide) (by decide))) (ext_split (runD V_c0_e3.down w_c0_e3_12.down (by decide) (by decide)) (runD V_c0_e3.down w_c0_e3_13.down (by decide) (by decide))))))
private def F_c0_e4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (229, 4)]
private def I_c0_e4 : List (ℕ × ℕ) := [(0, 1), (3, 857294546466), (857294546468, 857294546469), (866268421515, 866268421516), (866268421518, 1723562967981), (1723562967983, 1723562967984)]
private def V_c0_e4 : PLift (RootOK F_c0_e4 I_c0_e4 = true) := ⟨by decide +kernel⟩
private def w_c0_e4_0 : PLift ((go 3 F_c0_e4 (pp F_c0_e4) (ps F_c0_e4) 231 257 I_c0_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e4_1 : PLift ((go 3 F_c0_e4 (pp F_c0_e4) (ps F_c0_e4) 257 277 I_c0_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e4_2 : PLift ((go 3 F_c0_e4 (pp F_c0_e4) (ps F_c0_e4) 277 307 I_c0_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e4_3 : PLift ((go 3 F_c0_e4 (pp F_c0_e4) (ps F_c0_e4) 307 331 I_c0_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e4_4 : PLift ((go 3 F_c0_e4 (pp F_c0_e4) (ps F_c0_e4) 331 353 I_c0_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e4_5 : PLift ((go 3 F_c0_e4 (pp F_c0_e4) (ps F_c0_e4) 353 379 I_c0_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e4_6 : PLift ((go 3 F_c0_e4 (pp F_c0_e4) (ps F_c0_e4) 379 401 I_c0_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e4_7 : PLift ((go 3 F_c0_e4 (pp F_c0_e4) (ps F_c0_e4) 401 431 I_c0_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e4_8 : PLift ((go 3 F_c0_e4 (pp F_c0_e4) (ps F_c0_e4) 431 449 I_c0_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e4_9 : PLift ((go 3 F_c0_e4 (pp F_c0_e4) (ps F_c0_e4) 449 467 I_c0_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e4_10 : PLift ((go 3 F_c0_e4 (pp F_c0_e4) (ps F_c0_e4) 467 499 I_c0_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e4_11 : PLift ((go 3 F_c0_e4 (pp F_c0_e4) (ps F_c0_e4) 499 523 I_c0_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e4_12 : PLift ((go 3 F_c0_e4 (pp F_c0_e4) (ps F_c0_e4) 523 563 I_c0_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c0_e4_13 : PLift ((go 3 F_c0_e4 (pp F_c0_e4) (ps F_c0_e4) 563 0 I_c0_e4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma ext_c0_e4 : Ext F_c0_e4 231 0 3 := (ext_split (ext_split (ext_split (runD V_c0_e4.down w_c0_e4_0.down (by decide) (by decide)) (ext_split (runD V_c0_e4.down w_c0_e4_1.down (by decide) (by decide)) (runD V_c0_e4.down w_c0_e4_2.down (by decide) (by decide)))) (ext_split (ext_split (runD V_c0_e4.down w_c0_e4_3.down (by decide) (by decide)) (runD V_c0_e4.down w_c0_e4_4.down (by decide) (by decide))) (ext_split (runD V_c0_e4.down w_c0_e4_5.down (by decide) (by decide)) (runD V_c0_e4.down w_c0_e4_6.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c0_e4.down w_c0_e4_7.down (by decide) (by decide)) (ext_split (runD V_c0_e4.down w_c0_e4_8.down (by decide) (by decide)) (runD V_c0_e4.down w_c0_e4_9.down (by decide) (by decide)))) (ext_split (ext_split (runD V_c0_e4.down w_c0_e4_10.down (by decide) (by decide)) (runD V_c0_e4.down w_c0_e4_11.down (by decide) (by decide))) (ext_split (runD V_c0_e4.down w_c0_e4_12.down (by decide) (by decide)) (runD V_c0_e4.down w_c0_e4_13.down (by decide) (by decide))))))
private def F_c1_e2 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 2)]
private def I_c1_e2 : List (ℕ × ℕ) := [(0, 1), (3, 20570130), (20570132, 20570133), (20805435, 20805436), (20805438, 41375565), (41375567, 41375568)]
private def V_c1_e2 : PLift (RootOK F_c1_e2 I_c1_e2 = true) := ⟨by decide +kernel⟩
private def w_c1_e2_0 : PLift ((go 3 F_c1_e2 (pp F_c1_e2) (ps F_c1_e2) 259 281 I_c1_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e2_1 : PLift ((go 3 F_c1_e2 (pp F_c1_e2) (ps F_c1_e2) 281 311 I_c1_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e2_2 : PLift ((go 3 F_c1_e2 (pp F_c1_e2) (ps F_c1_e2) 311 337 I_c1_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e2_3 : PLift ((go 3 F_c1_e2 (pp F_c1_e2) (ps F_c1_e2) 337 359 I_c1_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e2_4 : PLift ((go 3 F_c1_e2 (pp F_c1_e2) (ps F_c1_e2) 359 383 I_c1_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e2_5 : PLift ((go 3 F_c1_e2 (pp F_c1_e2) (ps F_c1_e2) 383 409 I_c1_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e2_6 : PLift ((go 3 F_c1_e2 (pp F_c1_e2) (ps F_c1_e2) 409 433 I_c1_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e2_7 : PLift ((go 3 F_c1_e2 (pp F_c1_e2) (ps F_c1_e2) 433 457 I_c1_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e2_8 : PLift ((go 3 F_c1_e2 (pp F_c1_e2) (ps F_c1_e2) 457 479 I_c1_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e2_9 : PLift ((go 3 F_c1_e2 (pp F_c1_e2) (ps F_c1_e2) 479 503 I_c1_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e2_10 : PLift ((go 3 F_c1_e2 (pp F_c1_e2) (ps F_c1_e2) 503 0 I_c1_e2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma ext_c1_e2 : Ext F_c1_e2 259 0 3 := (ext_split (ext_split (ext_split (runD V_c1_e2.down w_c1_e2_0.down (by decide) (by decide)) (runD V_c1_e2.down w_c1_e2_1.down (by decide) (by decide))) (ext_split (runD V_c1_e2.down w_c1_e2_2.down (by decide) (by decide)) (ext_split (runD V_c1_e2.down w_c1_e2_3.down (by decide) (by decide)) (runD V_c1_e2.down w_c1_e2_4.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c1_e2.down w_c1_e2_5.down (by decide) (by decide)) (ext_split (runD V_c1_e2.down w_c1_e2_6.down (by decide) (by decide)) (runD V_c1_e2.down w_c1_e2_7.down (by decide) (by decide)))) (ext_split (runD V_c1_e2.down w_c1_e2_8.down (by decide) (by decide)) (ext_split (runD V_c1_e2.down w_c1_e2_9.down (by decide) (by decide)) (runD V_c1_e2.down w_c1_e2_10.down (by decide) (by decide))))))
private def F_c1_e3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 3)]
private def I_c1_e3 : List (ℕ × ℕ) := [(0, 1), (3, 5286524802), (5286524804, 5286524805), (5346996795, 5346996796), (5346996798, 10633521597), (10633521599, 10633521600)]
private def V_c1_e3 : PLift (RootOK F_c1_e3 I_c1_e3 = true) := ⟨by decide +kernel⟩
private def w_c1_e3_0 : PLift ((go 3 F_c1_e3 (pp F_c1_e3) (ps F_c1_e3) 259 281 I_c1_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e3_1 : PLift ((go 3 F_c1_e3 (pp F_c1_e3) (ps F_c1_e3) 281 311 I_c1_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e3_2 : PLift ((go 3 F_c1_e3 (pp F_c1_e3) (ps F_c1_e3) 311 337 I_c1_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e3_3 : PLift ((go 3 F_c1_e3 (pp F_c1_e3) (ps F_c1_e3) 337 359 I_c1_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e3_4 : PLift ((go 3 F_c1_e3 (pp F_c1_e3) (ps F_c1_e3) 359 383 I_c1_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e3_5 : PLift ((go 3 F_c1_e3 (pp F_c1_e3) (ps F_c1_e3) 383 409 I_c1_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e3_6 : PLift ((go 3 F_c1_e3 (pp F_c1_e3) (ps F_c1_e3) 409 433 I_c1_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e3_7 : PLift ((go 3 F_c1_e3 (pp F_c1_e3) (ps F_c1_e3) 433 457 I_c1_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e3_8 : PLift ((go 3 F_c1_e3 (pp F_c1_e3) (ps F_c1_e3) 457 479 I_c1_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e3_9 : PLift ((go 3 F_c1_e3 (pp F_c1_e3) (ps F_c1_e3) 479 503 I_c1_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e3_10 : PLift ((go 3 F_c1_e3 (pp F_c1_e3) (ps F_c1_e3) 503 0 I_c1_e3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma ext_c1_e3 : Ext F_c1_e3 259 0 3 := (ext_split (ext_split (ext_split (runD V_c1_e3.down w_c1_e3_0.down (by decide) (by decide)) (runD V_c1_e3.down w_c1_e3_1.down (by decide) (by decide))) (ext_split (runD V_c1_e3.down w_c1_e3_2.down (by decide) (by decide)) (ext_split (runD V_c1_e3.down w_c1_e3_3.down (by decide) (by decide)) (runD V_c1_e3.down w_c1_e3_4.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c1_e3.down w_c1_e3_5.down (by decide) (by decide)) (ext_split (runD V_c1_e3.down w_c1_e3_6.down (by decide) (by decide)) (runD V_c1_e3.down w_c1_e3_7.down (by decide) (by decide)))) (ext_split (runD V_c1_e3.down w_c1_e3_8.down (by decide) (by decide)) (ext_split (runD V_c1_e3.down w_c1_e3_9.down (by decide) (by decide)) (runD V_c1_e3.down w_c1_e3_10.down (by decide) (by decide))))))
private def F_c1_e4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 4)]
private def I_c1_e4 : List (ℕ × ℕ) := [(0, 1), (3, 1358636875506), (1358636875508, 1358636875509), (1374178176315, 1374178176316), (1374178176318, 2732815051821), (2732815051823, 2732815051824)]
private def V_c1_e4 : PLift (RootOK F_c1_e4 I_c1_e4 = true) := ⟨by decide +kernel⟩
private def w_c1_e4_0 : PLift ((go 3 F_c1_e4 (pp F_c1_e4) (ps F_c1_e4) 259 281 I_c1_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e4_1 : PLift ((go 3 F_c1_e4 (pp F_c1_e4) (ps F_c1_e4) 281 311 I_c1_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e4_2 : PLift ((go 3 F_c1_e4 (pp F_c1_e4) (ps F_c1_e4) 311 337 I_c1_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e4_3 : PLift ((go 3 F_c1_e4 (pp F_c1_e4) (ps F_c1_e4) 337 359 I_c1_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e4_4 : PLift ((go 3 F_c1_e4 (pp F_c1_e4) (ps F_c1_e4) 359 383 I_c1_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e4_5 : PLift ((go 3 F_c1_e4 (pp F_c1_e4) (ps F_c1_e4) 383 409 I_c1_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e4_6 : PLift ((go 3 F_c1_e4 (pp F_c1_e4) (ps F_c1_e4) 409 433 I_c1_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e4_7 : PLift ((go 3 F_c1_e4 (pp F_c1_e4) (ps F_c1_e4) 433 457 I_c1_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e4_8 : PLift ((go 3 F_c1_e4 (pp F_c1_e4) (ps F_c1_e4) 457 479 I_c1_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e4_9 : PLift ((go 3 F_c1_e4 (pp F_c1_e4) (ps F_c1_e4) 479 503 I_c1_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c1_e4_10 : PLift ((go 3 F_c1_e4 (pp F_c1_e4) (ps F_c1_e4) 503 0 I_c1_e4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma ext_c1_e4 : Ext F_c1_e4 259 0 3 := (ext_split (ext_split (ext_split (runD V_c1_e4.down w_c1_e4_0.down (by decide) (by decide)) (runD V_c1_e4.down w_c1_e4_1.down (by decide) (by decide))) (ext_split (runD V_c1_e4.down w_c1_e4_2.down (by decide) (by decide)) (ext_split (runD V_c1_e4.down w_c1_e4_3.down (by decide) (by decide)) (runD V_c1_e4.down w_c1_e4_4.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c1_e4.down w_c1_e4_5.down (by decide) (by decide)) (ext_split (runD V_c1_e4.down w_c1_e4_6.down (by decide) (by decide)) (runD V_c1_e4.down w_c1_e4_7.down (by decide) (by decide)))) (ext_split (runD V_c1_e4.down w_c1_e4_8.down (by decide) (by decide)) (ext_split (runD V_c1_e4.down w_c1_e4_9.down (by decide) (by decide)) (runD V_c1_e4.down w_c1_e4_10.down (by decide) (by decide))))))
private def F_c2_e1 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (233, 1)]
private def I_c2_e1 : List (ℕ × ℕ) := [(0, 1), (3, 72618), (72620, 72621), (73395, 73396), (73398, 146013), (146015, 146016)]
private def V_c2_e1 : PLift (RootOK F_c2_e1 I_c2_e1 = true) := ⟨by decide +kernel⟩
private def w_c2_e1_0 : PLift ((go 3 F_c2_e1 (pp F_c2_e1) (ps F_c2_e1) 235 263 I_c2_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c2_e1_1 : PLift ((go 3 F_c2_e1 (pp F_c2_e1) (ps F_c2_e1) 263 281 I_c2_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c2_e1_2 : PLift ((go 3 F_c2_e1 (pp F_c2_e1) (ps F_c2_e1) 281 311 I_c2_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c2_e1_3 : PLift ((go 3 F_c2_e1 (pp F_c2_e1) (ps F_c2_e1) 311 337 I_c2_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c2_e1_4 : PLift ((go 3 F_c2_e1 (pp F_c2_e1) (ps F_c2_e1) 337 359 I_c2_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c2_e1_5 : PLift ((go 3 F_c2_e1 (pp F_c2_e1) (ps F_c2_e1) 359 383 I_c2_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c2_e1_6 : PLift ((go 3 F_c2_e1 (pp F_c2_e1) (ps F_c2_e1) 383 409 I_c2_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c2_e1_7 : PLift ((go 3 F_c2_e1 (pp F_c2_e1) (ps F_c2_e1) 409 433 I_c2_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c2_e1_8 : PLift ((go 3 F_c2_e1 (pp F_c2_e1) (ps F_c2_e1) 433 457 I_c2_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c2_e1_9 : PLift ((go 3 F_c2_e1 (pp F_c2_e1) (ps F_c2_e1) 457 479 I_c2_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c2_e1_10 : PLift ((go 3 F_c2_e1 (pp F_c2_e1) (ps F_c2_e1) 479 503 I_c2_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c2_e1_11 : PLift ((go 3 F_c2_e1 (pp F_c2_e1) (ps F_c2_e1) 503 541 I_c2_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c2_e1_12 : PLift ((go 3 F_c2_e1 (pp F_c2_e1) (ps F_c2_e1) 541 0 I_c2_e1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma ext_c2_e1 : Ext F_c2_e1 235 0 3 := (ext_split (ext_split (ext_split (runD V_c2_e1.down w_c2_e1_0.down (by decide) (by decide)) (ext_split (runD V_c2_e1.down w_c2_e1_1.down (by decide) (by decide)) (runD V_c2_e1.down w_c2_e1_2.down (by decide) (by decide)))) (ext_split (runD V_c2_e1.down w_c2_e1_3.down (by decide) (by decide)) (ext_split (runD V_c2_e1.down w_c2_e1_4.down (by decide) (by decide)) (runD V_c2_e1.down w_c2_e1_5.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c2_e1.down w_c2_e1_6.down (by decide) (by decide)) (ext_split (runD V_c2_e1.down w_c2_e1_7.down (by decide) (by decide)) (runD V_c2_e1.down w_c2_e1_8.down (by decide) (by decide)))) (ext_split (ext_split (runD V_c2_e1.down w_c2_e1_9.down (by decide) (by decide)) (runD V_c2_e1.down w_c2_e1_10.down (by decide) (by decide))) (ext_split (runD V_c2_e1.down w_c2_e1_11.down (by decide) (by decide)) (runD V_c2_e1.down w_c2_e1_12.down (by decide) (by decide))))))
private def F_c3_e1 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (263, 1)]
private def I_c3_e1 : List (ℕ × ℕ) := [(0, 1), (3, 81888), (81890, 81891), (82845, 82846), (82848, 164733), (164735, 164736)]
private def V_c3_e1 : PLift (RootOK F_c3_e1 I_c3_e1 = true) := ⟨by decide +kernel⟩
private def w_c3_e1_0 : PLift ((go 3 F_c3_e1 (pp F_c3_e1) (ps F_c3_e1) 265 283 I_c3_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e1_1 : PLift ((go 3 F_c3_e1 (pp F_c3_e1) (ps F_c3_e1) 283 313 I_c3_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e1_2 : PLift ((go 3 F_c3_e1 (pp F_c3_e1) (ps F_c3_e1) 313 347 I_c3_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e1_3 : PLift ((go 3 F_c3_e1 (pp F_c3_e1) (ps F_c3_e1) 347 367 I_c3_e1 [[331, 131, 240, 291, 35, 57, 48, 9, 1, 0]]).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e1_4 : PLift ((go 3 F_c3_e1 (pp F_c3_e1) (ps F_c3_e1) 367 389 I_c3_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e1_5 : PLift ((go 3 F_c3_e1 (pp F_c3_e1) (ps F_c3_e1) 389 419 I_c3_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e1_6 : PLift ((go 3 F_c3_e1 (pp F_c3_e1) (ps F_c3_e1) 419 439 I_c3_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e1_7 : PLift ((go 3 F_c3_e1 (pp F_c3_e1) (ps F_c3_e1) 439 461 I_c3_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e1_8 : PLift ((go 3 F_c3_e1 (pp F_c3_e1) (ps F_c3_e1) 461 487 I_c3_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e1_9 : PLift ((go 3 F_c3_e1 (pp F_c3_e1) (ps F_c3_e1) 487 509 I_c3_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e1_10 : PLift ((go 3 F_c3_e1 (pp F_c3_e1) (ps F_c3_e1) 509 0 I_c3_e1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma ext_c3_e1 : Ext F_c3_e1 265 0 3 := (ext_split (ext_split (ext_split (runD V_c3_e1.down w_c3_e1_0.down (by decide) (by decide)) (runD V_c3_e1.down w_c3_e1_1.down (by decide) (by decide))) (ext_split (runD V_c3_e1.down w_c3_e1_2.down (by decide) (by decide)) (ext_split (runD V_c3_e1.down w_c3_e1_3.down (by decide) (by decide)) (runD V_c3_e1.down w_c3_e1_4.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c3_e1.down w_c3_e1_5.down (by decide) (by decide)) (ext_split (runD V_c3_e1.down w_c3_e1_6.down (by decide) (by decide)) (runD V_c3_e1.down w_c3_e1_7.down (by decide) (by decide)))) (ext_split (runD V_c3_e1.down w_c3_e1_8.down (by decide) (by decide)) (ext_split (runD V_c3_e1.down w_c3_e1_9.down (by decide) (by decide)) (runD V_c3_e1.down w_c3_e1_10.down (by decide) (by decide))))))
private def F_c3_e2 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (263, 2)]
private def I_c3_e2 : List (ℕ × ℕ) := [(0, 1), (3, 21537954), (21537956, 21537957), (21788235, 21788236), (21788238, 43326189), (43326191, 43326192)]
private def V_c3_e2 : PLift (RootOK F_c3_e2 I_c3_e2 = true) := ⟨by decide +kernel⟩
private def w_c3_e2_0 : PLift ((go 3 F_c3_e2 (pp F_c3_e2) (ps F_c3_e2) 265 283 I_c3_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e2_1 : PLift ((go 3 F_c3_e2 (pp F_c3_e2) (ps F_c3_e2) 283 313 I_c3_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e2_2 : PLift ((go 3 F_c3_e2 (pp F_c3_e2) (ps F_c3_e2) 313 347 I_c3_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e2_3 : PLift ((go 3 F_c3_e2 (pp F_c3_e2) (ps F_c3_e2) 347 367 I_c3_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e2_4 : PLift ((go 3 F_c3_e2 (pp F_c3_e2) (ps F_c3_e2) 367 389 I_c3_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e2_5 : PLift ((go 3 F_c3_e2 (pp F_c3_e2) (ps F_c3_e2) 389 419 I_c3_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e2_6 : PLift ((go 3 F_c3_e2 (pp F_c3_e2) (ps F_c3_e2) 419 439 I_c3_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e2_7 : PLift ((go 3 F_c3_e2 (pp F_c3_e2) (ps F_c3_e2) 439 461 I_c3_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e2_8 : PLift ((go 3 F_c3_e2 (pp F_c3_e2) (ps F_c3_e2) 461 487 I_c3_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e2_9 : PLift ((go 3 F_c3_e2 (pp F_c3_e2) (ps F_c3_e2) 487 509 I_c3_e2 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e2_10 : PLift ((go 3 F_c3_e2 (pp F_c3_e2) (ps F_c3_e2) 509 0 I_c3_e2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma ext_c3_e2 : Ext F_c3_e2 265 0 3 := (ext_split (ext_split (ext_split (runD V_c3_e2.down w_c3_e2_0.down (by decide) (by decide)) (runD V_c3_e2.down w_c3_e2_1.down (by decide) (by decide))) (ext_split (runD V_c3_e2.down w_c3_e2_2.down (by decide) (by decide)) (ext_split (runD V_c3_e2.down w_c3_e2_3.down (by decide) (by decide)) (runD V_c3_e2.down w_c3_e2_4.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c3_e2.down w_c3_e2_5.down (by decide) (by decide)) (ext_split (runD V_c3_e2.down w_c3_e2_6.down (by decide) (by decide)) (runD V_c3_e2.down w_c3_e2_7.down (by decide) (by decide)))) (ext_split (runD V_c3_e2.down w_c3_e2_8.down (by decide) (by decide)) (ext_split (runD V_c3_e2.down w_c3_e2_9.down (by decide) (by decide)) (runD V_c3_e2.down w_c3_e2_10.down (by decide) (by decide))))))
private def F_c3_e3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (263, 3)]
private def I_c3_e3 : List (ℕ × ℕ) := [(0, 1), (3, 5664483312), (5664483314, 5664483315), (5730305805, 5730305806), (5730305808, 11394789117), (11394789119, 11394789120)]
private def V_c3_e3 : PLift (RootOK F_c3_e3 I_c3_e3 = true) := ⟨by decide +kernel⟩
private def w_c3_e3_0 : PLift ((go 3 F_c3_e3 (pp F_c3_e3) (ps F_c3_e3) 265 283 I_c3_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e3_1 : PLift ((go 3 F_c3_e3 (pp F_c3_e3) (ps F_c3_e3) 283 313 I_c3_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e3_2 : PLift ((go 3 F_c3_e3 (pp F_c3_e3) (ps F_c3_e3) 313 347 I_c3_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e3_3 : PLift ((go 3 F_c3_e3 (pp F_c3_e3) (ps F_c3_e3) 347 367 I_c3_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e3_4 : PLift ((go 3 F_c3_e3 (pp F_c3_e3) (ps F_c3_e3) 367 389 I_c3_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e3_5 : PLift ((go 3 F_c3_e3 (pp F_c3_e3) (ps F_c3_e3) 389 419 I_c3_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e3_6 : PLift ((go 3 F_c3_e3 (pp F_c3_e3) (ps F_c3_e3) 419 439 I_c3_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e3_7 : PLift ((go 3 F_c3_e3 (pp F_c3_e3) (ps F_c3_e3) 439 461 I_c3_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e3_8 : PLift ((go 3 F_c3_e3 (pp F_c3_e3) (ps F_c3_e3) 461 487 I_c3_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e3_9 : PLift ((go 3 F_c3_e3 (pp F_c3_e3) (ps F_c3_e3) 487 509 I_c3_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e3_10 : PLift ((go 3 F_c3_e3 (pp F_c3_e3) (ps F_c3_e3) 509 0 I_c3_e3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma ext_c3_e3 : Ext F_c3_e3 265 0 3 := (ext_split (ext_split (ext_split (runD V_c3_e3.down w_c3_e3_0.down (by decide) (by decide)) (runD V_c3_e3.down w_c3_e3_1.down (by decide) (by decide))) (ext_split (runD V_c3_e3.down w_c3_e3_2.down (by decide) (by decide)) (ext_split (runD V_c3_e3.down w_c3_e3_3.down (by decide) (by decide)) (runD V_c3_e3.down w_c3_e3_4.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c3_e3.down w_c3_e3_5.down (by decide) (by decide)) (ext_split (runD V_c3_e3.down w_c3_e3_6.down (by decide) (by decide)) (runD V_c3_e3.down w_c3_e3_7.down (by decide) (by decide)))) (ext_split (runD V_c3_e3.down w_c3_e3_8.down (by decide) (by decide)) (ext_split (runD V_c3_e3.down w_c3_e3_9.down (by decide) (by decide)) (runD V_c3_e3.down w_c3_e3_10.down (by decide) (by decide))))))
private def F_c3_e4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (263, 4)]
private def I_c3_e4 : List (ℕ × ℕ) := [(0, 1), (3, 1489759112466), (1489759112468, 1489759112469), (1507070426715, 1507070426716), (1507070426718, 2996829539181), (2996829539183, 2996829539184)]
private def V_c3_e4 : PLift (RootOK F_c3_e4 I_c3_e4 = true) := ⟨by decide +kernel⟩
private def w_c3_e4_0 : PLift ((go 3 F_c3_e4 (pp F_c3_e4) (ps F_c3_e4) 265 283 I_c3_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e4_1 : PLift ((go 3 F_c3_e4 (pp F_c3_e4) (ps F_c3_e4) 283 313 I_c3_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e4_2 : PLift ((go 3 F_c3_e4 (pp F_c3_e4) (ps F_c3_e4) 313 347 I_c3_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e4_3 : PLift ((go 3 F_c3_e4 (pp F_c3_e4) (ps F_c3_e4) 347 367 I_c3_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e4_4 : PLift ((go 3 F_c3_e4 (pp F_c3_e4) (ps F_c3_e4) 367 389 I_c3_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e4_5 : PLift ((go 3 F_c3_e4 (pp F_c3_e4) (ps F_c3_e4) 389 419 I_c3_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e4_6 : PLift ((go 3 F_c3_e4 (pp F_c3_e4) (ps F_c3_e4) 419 439 I_c3_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e4_7 : PLift ((go 3 F_c3_e4 (pp F_c3_e4) (ps F_c3_e4) 439 461 I_c3_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e4_8 : PLift ((go 3 F_c3_e4 (pp F_c3_e4) (ps F_c3_e4) 461 487 I_c3_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e4_9 : PLift ((go 3 F_c3_e4 (pp F_c3_e4) (ps F_c3_e4) 487 509 I_c3_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c3_e4_10 : PLift ((go 3 F_c3_e4 (pp F_c3_e4) (ps F_c3_e4) 509 0 I_c3_e4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma ext_c3_e4 : Ext F_c3_e4 265 0 3 := (ext_split (ext_split (ext_split (runD V_c3_e4.down w_c3_e4_0.down (by decide) (by decide)) (runD V_c3_e4.down w_c3_e4_1.down (by decide) (by decide))) (ext_split (runD V_c3_e4.down w_c3_e4_2.down (by decide) (by decide)) (ext_split (runD V_c3_e4.down w_c3_e4_3.down (by decide) (by decide)) (runD V_c3_e4.down w_c3_e4_4.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c3_e4.down w_c3_e4_5.down (by decide) (by decide)) (ext_split (runD V_c3_e4.down w_c3_e4_6.down (by decide) (by decide)) (runD V_c3_e4.down w_c3_e4_7.down (by decide) (by decide)))) (ext_split (runD V_c3_e4.down w_c3_e4_8.down (by decide) (by decide)) (ext_split (runD V_c3_e4.down w_c3_e4_9.down (by decide) (by decide)) (runD V_c3_e4.down w_c3_e4_10.down (by decide) (by decide))))))
private def F_c4_e3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 3)]
private def I_c4_e3 : List (ℕ × ℕ) := [(0, 1), (3, 1852846398), (1852846400, 1852846401), (1867868415, 1867868416), (1867868418, 3720714813), (3720714815, 3720714816)]
private def V_c4_e3 : PLift (RootOK F_c4_e3 I_c4_e3 = true) := ⟨by decide +kernel⟩
private def w_c4_e3_0 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 183 251 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_1 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 251 257 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_2 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 257 263 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_3 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 263 269 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_4 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 269 271 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_5 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 271 277 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_6 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 277 281 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_7 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 281 283 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_8 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 283 293 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_9 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 293 307 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_10 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 307 311 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_11 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 311 313 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_12 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 313 317 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_13 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 317 331 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_14 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 331 337 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_15 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 337 347 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_16 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 347 349 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_17 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 349 353 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_18 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 353 359 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_19 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 359 367 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_20 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 367 373 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_21 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 373 379 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_22 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 379 383 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_23 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 383 389 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_24 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 389 397 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_25 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 397 401 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_26 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 401 409 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_27 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 409 419 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_28 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 419 421 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_29 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 421 431 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_30 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 431 433 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_31 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 433 439 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_32 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 439 443 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_33 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 443 449 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_34 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 449 457 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_35 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 457 461 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_36 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 461 463 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_37 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 463 467 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_38 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 467 479 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_39 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 479 487 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_40 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 487 491 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_41 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 491 499 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_42 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 499 503 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_43 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 503 509 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_44 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 509 521 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_45 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 521 523 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_46 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 523 541 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_47 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 541 547 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_48 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 547 557 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_49 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 557 563 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_50 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 563 569 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_51 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 569 571 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_52 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 571 577 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_53 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 577 587 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_54 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 587 593 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_55 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 593 599 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_56 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 599 601 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_57 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 601 607 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_58 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 607 613 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_59 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 613 617 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_60 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 617 619 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_61 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 619 631 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_62 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 631 641 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_63 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 641 643 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_64 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 643 647 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_65 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 647 653 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_66 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 653 659 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_67 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 659 661 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_68 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 661 673 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_69 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 673 677 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_70 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 677 683 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_71 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 683 691 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_72 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 691 701 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_73 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 701 709 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_74 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 709 719 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_75 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 719 727 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_76 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 727 733 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_77 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 733 739 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_78 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 739 743 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e3_79 : PLift ((go 3 F_c4_e3 (pp F_c4_e3) (ps F_c4_e3) 743 0 I_c4_e3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma ext_c4_e3 : Ext F_c4_e3 183 0 3 := (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_0.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_1.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_2.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_3.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_4.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_5.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_6.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_7.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_8.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_9.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_10.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_11.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_12.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_13.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_14.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_15.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_16.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_17.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_18.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_19.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_20.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_21.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_22.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_23.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_24.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_25.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_26.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_27.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_28.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_29.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_30.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_31.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_32.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_33.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_34.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_35.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_36.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_37.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_38.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_39.down (by decide) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_40.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_41.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_42.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_43.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_44.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_45.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_46.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_47.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_48.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_49.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_50.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_51.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_52.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_53.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_54.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_55.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_56.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_57.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_58.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_59.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_60.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_61.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_62.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_63.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_64.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_65.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_66.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_67.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_68.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_69.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_70.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_71.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_72.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_73.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_74.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c4_e3.down w_c4_e3_75.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_76.down (by decide) (by decide))) (ext_split (runD V_c4_e3.down w_c4_e3_77.down (by decide) (by decide)) (ext_split (runD V_c4_e3.down w_c4_e3_78.down (by decide) (by decide)) (runD V_c4_e3.down w_c4_e3_79.down (by decide) (by decide)))))))))
private def F_c4_e4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 4)]
private def I_c4_e4 : List (ℕ × ℕ) := [(0, 1), (3, 335365199202), (335365199204, 335365199205), (338084183115, 338084183116), (338084183118, 673449382317), (673449382319, 673449382320)]
private def V_c4_e4 : PLift (RootOK F_c4_e4 I_c4_e4 = true) := ⟨by decide +kernel⟩
private def w_c4_e4_0 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 183 251 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_1 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 251 271 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_2 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 271 293 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_3 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 293 317 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_4 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 317 349 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_5 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 349 373 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_6 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 373 397 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_7 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 397 421 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_8 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 421 443 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_9 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 443 463 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_10 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 463 491 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_11 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 491 521 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_12 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 521 557 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_13 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 557 577 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_14 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 577 601 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_15 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 601 619 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_16 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 619 647 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_17 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 647 673 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_18 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 673 701 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_19 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 701 733 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e4_20 : PLift ((go 3 F_c4_e4 (pp F_c4_e4) (ps F_c4_e4) 733 0 I_c4_e4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma ext_c4_e4 : Ext F_c4_e4 183 0 3 := (ext_split (ext_split (ext_split (ext_split (runD V_c4_e4.down w_c4_e4_0.down (by decide) (by decide)) (runD V_c4_e4.down w_c4_e4_1.down (by decide) (by decide))) (ext_split (runD V_c4_e4.down w_c4_e4_2.down (by decide) (by decide)) (ext_split (runD V_c4_e4.down w_c4_e4_3.down (by decide) (by decide)) (runD V_c4_e4.down w_c4_e4_4.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c4_e4.down w_c4_e4_5.down (by decide) (by decide)) (runD V_c4_e4.down w_c4_e4_6.down (by decide) (by decide))) (ext_split (runD V_c4_e4.down w_c4_e4_7.down (by decide) (by decide)) (ext_split (runD V_c4_e4.down w_c4_e4_8.down (by decide) (by decide)) (runD V_c4_e4.down w_c4_e4_9.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_c4_e4.down w_c4_e4_10.down (by decide) (by decide)) (runD V_c4_e4.down w_c4_e4_11.down (by decide) (by decide))) (ext_split (runD V_c4_e4.down w_c4_e4_12.down (by decide) (by decide)) (ext_split (runD V_c4_e4.down w_c4_e4_13.down (by decide) (by decide)) (runD V_c4_e4.down w_c4_e4_14.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c4_e4.down w_c4_e4_15.down (by decide) (by decide)) (ext_split (runD V_c4_e4.down w_c4_e4_16.down (by decide) (by decide)) (runD V_c4_e4.down w_c4_e4_17.down (by decide) (by decide)))) (ext_split (runD V_c4_e4.down w_c4_e4_18.down (by decide) (by decide)) (ext_split (runD V_c4_e4.down w_c4_e4_19.down (by decide) (by decide)) (runD V_c4_e4.down w_c4_e4_20.down (by decide) (by decide)))))))
private def F_c4_e5 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 5)]
private def I_c4_e5 : List (ℕ × ℕ) := [(0, 1), (3, 60701101056726), (60701101056728, 60701101056729), (61193237143815, 61193237143816), (61193237143818, 121894338200541), (121894338200543, 121894338200544)]
private def V_c4_e5 : PLift (RootOK F_c4_e5 I_c4_e5 = true) := ⟨by decide +kernel⟩
private def w_c4_e5_0 : PLift ((go 3 F_c4_e5 (pp F_c4_e5) (ps F_c4_e5) 183 251 I_c4_e5 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c4_e5_1 : PLift ((go 3 F_c4_e5 (pp F_c4_e5) (ps F_c4_e5) 251 0 I_c4_e5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma ext_c4_e5 : Ext F_c4_e5 183 0 3 := (ext_split (runD V_c4_e5.down w_c4_e5_0.down (by decide) (by decide)) (runD V_c4_e5.down w_c4_e5_1.down (by decide) (by decide)))
private def F_c5_e1 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 1)]
private def I_c5_e1 : List (ℕ × ℕ) := [(0, 1), (3, 69528), (69530, 69531), (70245, 70246), (70248, 139773), (139775, 139776)]
private def V_c5_e1 : PLift (RootOK F_c5_e1 I_c5_e1 = true) := ⟨by decide +kernel⟩
private def w_c5_e1_0 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 225 229 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_1 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 229 233 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_2 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 233 239 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_3 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 239 241 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_4 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 241 251 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_5 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 251 257 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_6 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 257 263 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_7 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 263 269 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_8 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 269 271 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_9 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 271 277 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_10 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 277 281 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_11 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 281 283 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_12 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 283 293 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_13 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 293 307 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_14 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 307 311 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_15 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 311 313 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_16 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 313 317 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_17 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 317 331 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_18 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 331 337 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_19 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 337 347 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_20 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 347 349 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_21 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 349 353 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_22 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 353 359 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_23 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 359 367 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_24 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 367 373 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_25 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 373 379 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_26 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 379 383 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_27 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 383 389 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_28 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 389 397 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_29 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 397 401 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_30 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 401 409 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_31 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 409 419 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_32 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 419 421 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_33 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 421 431 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_34 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 431 433 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_35 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 433 439 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_36 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 439 443 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_37 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 443 449 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_38 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 449 457 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_39 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 457 461 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_40 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 461 463 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_41 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 463 467 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_42 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 467 479 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_43 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 479 487 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_44 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 487 491 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_45 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 491 499 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_46 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 499 503 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_47 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 503 509 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_48 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 509 521 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_49 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 521 523 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_50 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 523 541 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_51 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 541 547 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_52 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 547 557 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_53 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 557 563 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_54 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 563 569 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_55 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 569 571 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_56 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 571 577 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_57 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 577 587 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private def w_c5_e1_58 : PLift ((go 3 F_c5_e1 (pp F_c5_e1) (ps F_c5_e1) 587 0 I_c5_e1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma ext_c5_e1 : Ext F_c5_e1 225 0 3 := (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_0.down (by decide) (by decide)) (ext_split (runD V_c5_e1.down w_c5_e1_1.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_2.down (by decide) (by decide)))) (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_3.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_4.down (by decide) (by decide))) (ext_split (runD V_c5_e1.down w_c5_e1_5.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_6.down (by decide) (by decide))))) (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_7.down (by decide) (by decide)) (ext_split (runD V_c5_e1.down w_c5_e1_8.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_9.down (by decide) (by decide)))) (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_10.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_11.down (by decide) (by decide))) (ext_split (runD V_c5_e1.down w_c5_e1_12.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_13.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_14.down (by decide) (by decide)) (ext_split (runD V_c5_e1.down w_c5_e1_15.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_16.down (by decide) (by decide)))) (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_17.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_18.down (by decide) (by decide))) (ext_split (runD V_c5_e1.down w_c5_e1_19.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_20.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_21.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_22.down (by decide) (by decide))) (ext_split (runD V_c5_e1.down w_c5_e1_23.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_24.down (by decide) (by decide)))) (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_25.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_26.down (by decide) (by decide))) (ext_split (runD V_c5_e1.down w_c5_e1_27.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_28.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_29.down (by decide) (by decide)) (ext_split (runD V_c5_e1.down w_c5_e1_30.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_31.down (by decide) (by decide)))) (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_32.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_33.down (by decide) (by decide))) (ext_split (runD V_c5_e1.down w_c5_e1_34.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_35.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_36.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_37.down (by decide) (by decide))) (ext_split (runD V_c5_e1.down w_c5_e1_38.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_39.down (by decide) (by decide)))) (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_40.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_41.down (by decide) (by decide))) (ext_split (runD V_c5_e1.down w_c5_e1_42.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_43.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_44.down (by decide) (by decide)) (ext_split (runD V_c5_e1.down w_c5_e1_45.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_46.down (by decide) (by decide)))) (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_47.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_48.down (by decide) (by decide))) (ext_split (runD V_c5_e1.down w_c5_e1_49.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_50.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_51.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_52.down (by decide) (by decide))) (ext_split (runD V_c5_e1.down w_c5_e1_53.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_54.down (by decide) (by decide)))) (ext_split (ext_split (runD V_c5_e1.down w_c5_e1_55.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_56.down (by decide) (by decide))) (ext_split (runD V_c5_e1.down w_c5_e1_57.down (by decide) (by decide)) (runD V_c5_e1.down w_c5_e1_58.down (by decide) (by decide))))))))

private lemma k_0 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (229, 2, false)] 231 0 3 (10 ^ 21) := by
  refine linkI (p := 229) (a := 2) (ex := false) (fun e he _ => ext_from (fs := [(3, 2), (5, 1), (7, 1)]) (p := 229) (s := 231) (U := 0) (k := 3) (E := 4) (a := 2) (by norm_num) (by decide) ?_ e he)
  intro e he1 he2
  interval_cases e
  exacts [ext_c0_e2, ext_c0_e3, ext_c0_e4]
private lemma k_1 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (257, 2, false)] 259 0 3 (10 ^ 21) := by
  refine linkI (p := 257) (a := 2) (ex := false) (fun e he _ => ext_from (fs := [(3, 2), (5, 1), (7, 1)]) (p := 257) (s := 259) (U := 0) (k := 3) (E := 4) (a := 2) (by norm_num) (by decide) ?_ e he)
  intro e he1 he2
  interval_cases e
  exacts [ext_c1_e2, ext_c1_e3, ext_c1_e4]
private lemma k_2 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (233, 1, true)] 235 0 3 (10 ^ 21) :=
  linkI (p := 233) (a := 1) (ex := true) (fun e _ hex => by obtain rfl := hex rfl; exact ext_c2_e1)
private lemma k_3 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (263, 1, false)] 265 0 3 (10 ^ 21) := by
  refine linkI (p := 263) (a := 1) (ex := false) (fun e he _ => ext_from (fs := [(3, 2), (5, 1), (7, 1)]) (p := 263) (s := 265) (U := 0) (k := 3) (E := 4) (a := 1) (by norm_num) (by decide) ?_ e he)
  intro e he1 he2
  interval_cases e
  exacts [ext_c3_e1, ext_c3_e2, ext_c3_e3, ext_c3_e4]
private lemma k_4 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (181, 3, false)] 183 0 3 (10 ^ 21) := by
  refine linkI (p := 181) (a := 3) (ex := false) (fun e he _ => ext_from (fs := [(3, 2), (5, 1), (7, 1)]) (p := 181) (s := 183) (U := 0) (k := 3) (E := 5) (a := 3) (by norm_num) (by decide) ?_ e he)
  intro e he1 he2
  interval_cases e
  exacts [ext_c4_e3, ext_c4_e4, ext_c4_e5]
private lemma k_5 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (223, 1, true)] 225 0 3 (10 ^ 21) :=
  linkI (p := 223) (a := 1) (ex := true) (fun e _ hex => by obtain rfl := hex rfl; exact ext_c5_e1)

end Erdos470H4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H3_R1.H4]
  exact ⟨Erdos470H4.k_0, Erdos470H4.k_1, Erdos470H4.k_2, Erdos470H4.k_3, Erdos470H4.k_4, Erdos470H4.k_5⟩
