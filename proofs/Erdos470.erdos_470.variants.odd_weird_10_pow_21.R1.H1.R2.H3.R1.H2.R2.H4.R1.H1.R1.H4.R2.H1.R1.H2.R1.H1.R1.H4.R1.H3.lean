import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H4.R1.H3: odd weird numbers below 10^21 with prefix 3^2*5*7 and first new prime and exponent as listed in the statement. A kernel-checked exhaustive search over the remaining primes with abundance and size caps; the last prime uses subset-sum interval lists; the search is cut into PLift checks joined by ext_split, ext_peel, ext_from, and linkI. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the sibling proofs H1/H2 (PRs 235310, 235023). -/
namespace Erdos470S173H3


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


private def F_h3r0 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (241, 1)]
private def I_h3r0 : List (ℕ × ℕ) := [(0, 1), (3, 18098232), (18098234, 18098235), (18143685, 18143686), (18143688, 36241917), (36241919, 36241920)]
private def V_h3r0 : PLift (RootOK F_h3r0 I_h3r0 = true) := ⟨by decide +kernel⟩
private def c_h3w0 : PLift ((go 2 F_h3r0 (pp F_h3r0) (ps F_h3r0) 243 0 I_h3r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n0 : Ext F_h3r0 243 0 2 :=
  (runD V_h3r0.down c_h3w0.down (by decide) (by decide))
private def F_h3r1 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (241, 2)]
private def I_h3r1 : List (ℕ × ℕ) := [(0, 1), (3, 4361824392), (4361824394, 4361824395), (4372628085, 4372628086), (4372628088, 8734452477), (8734452479, 8734452480)]
private def V_h3r1 : PLift (RootOK F_h3r1 I_h3r1 = true) := ⟨by decide +kernel⟩
private def c_h3w1 : PLift ((go 2 F_h3r1 (pp F_h3r1) (ps F_h3r1) 243 0 I_h3r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n1 : Ext F_h3r1 243 0 2 :=
  (runD V_h3r1.down c_h3w1.down (by decide) (by decide))
private def F_h3r2 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (241, 3)]
private def I_h3r2 : List (ℕ × ℕ) := [(0, 1), (3, 1051199828952), (1051199828954, 1051199828955), (1053803368485, 1053803368486), (1053803368488, 2105003197437), (2105003197439, 2105003197440)]
private def V_h3r2 : PLift (RootOK F_h3r2 I_h3r2 = true) := ⟨by decide +kernel⟩
private def c_h3w2 : PLift ((go 2 F_h3r2 (pp F_h3r2) (ps F_h3r2) 243 0 I_h3r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n2 : Ext F_h3r2 243 0 2 :=
  (runD V_h3r2.down c_h3w2.down (by decide) (by decide))
private def F_h3r3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (241, 4)]
private def I_h3r3 : List (ℕ × ℕ) := [(0, 1), (3, 253339158927912), (253339158927914, 253339158927915), (253966611804885, 253966611804886), (253966611804888, 507305770732797), (507305770732799, 507305770732800)]
private def V_h3r3 : PLift (RootOK F_h3r3 I_h3r3 = true) := ⟨by decide +kernel⟩
private def c_h3w3 : PLift ((go 2 F_h3r3 (pp F_h3r3) (ps F_h3r3) 243 0 I_h3r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n3 : Ext F_h3r3 243 0 2 :=
  (runD V_h3r3.down c_h3w3.down (by decide) (by decide))
private def F_h3r4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1)]
private def I_h3r4 : List (ℕ × ℕ) := [(0, 1), (3, 74472), (74474, 74475), (75285, 75286), (75288, 149757), (149759, 149760)]
private def V_h3r4 : PLift (RootOK F_h3r4 I_h3r4 = true) := ⟨by decide +kernel⟩
private def c_h3w4 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 243 251 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r5 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (251, 1)]
private def I_h3r5 : List (ℕ × ℕ) := [(0, 1), (3, 18842982), (18842984, 18842985), (18896535, 18896536), (18896538, 37739517), (37739519, 37739520)]
private def V_h3r5 : PLift (RootOK F_h3r5 I_h3r5 = true) := ⟨by decide +kernel⟩
private def c_h3w5 : PLift ((go 2 F_h3r5 (pp F_h3r5) (ps F_h3r5) 253 0 I_h3r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n4 : Ext F_h3r5 253 0 2 :=
  (runD V_h3r5.down c_h3w5.down (by decide) (by decide))
private def F_h3r6 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (251, 2)]
private def I_h3r6 : List (ℕ × ℕ) := [(0, 1), (3, 4729738992), (4729738994, 4729738995), (4743030285, 4743030286), (4743030288, 9472769277), (9472769279, 9472769280)]
private def V_h3r6 : PLift (RootOK F_h3r6 I_h3r6 = true) := ⟨by decide +kernel⟩
private def c_h3w6 : PLift ((go 2 F_h3r6 (pp F_h3r6) (ps F_h3r6) 253 0 I_h3r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n5 : Ext F_h3r6 253 0 2 :=
  (runD V_h3r6.down c_h3w6.down (by decide) (by decide))
private def F_h3r7 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (251, 3)]
private def I_h3r7 : List (ℕ × ℕ) := [(0, 1), (3, 1187164637502), (1187164637504, 1187164637505), (1190500601535, 1190500601536), (1190500601538, 2377665239037), (2377665239039, 2377665239040)]
private def V_h3r7 : PLift (RootOK F_h3r7 I_h3r7 = true) := ⟨by decide +kernel⟩
private def c_h3w7 : PLift ((go 2 F_h3r7 (pp F_h3r7) (ps F_h3r7) 253 0 I_h3r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n6 : Ext F_h3r7 253 0 2 :=
  (runD V_h3r7.down c_h3w7.down (by decide) (by decide))
private def F_h3r8 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (251, 4)]
private def I_h3r8 : List (ℕ × ℕ) := [(0, 1), (3, 297978324163512), (297978324163514, 297978324163515), (298815650985285, 298815650985286), (298815650985288, 596793975148797), (596793975148799, 596793975148800)]
private def V_h3r8 : PLift (RootOK F_h3r8 I_h3r8 = true) := ⟨by decide +kernel⟩
private def c_h3w8 : PLift ((go 2 F_h3r8 (pp F_h3r8) (ps F_h3r8) 253 0 I_h3r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n7 : Ext F_h3r8 253 0 2 :=
  (runD V_h3r8.down c_h3w8.down (by decide) (by decide))
private def c_h3w9 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 253 257 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r9 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (257, 1)]
private def I_h3r9 : List (ℕ × ℕ) := [(0, 1), (3, 19289832), (19289834, 19289835), (19348245, 19348246), (19348248, 38638077), (38638079, 38638080)]
private def V_h3r9 : PLift (RootOK F_h3r9 I_h3r9 = true) := ⟨by decide +kernel⟩
private def c_h3w10 : PLift ((go 2 F_h3r9 (pp F_h3r9) (ps F_h3r9) 259 0 I_h3r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n8 : Ext F_h3r9 259 0 2 :=
  (runD V_h3r9.down c_h3w10.down (by decide) (by decide))
private def F_h3r10 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (257, 2)]
private def I_h3r10 : List (ℕ × ℕ) := [(0, 1), (3, 4957637352), (4957637354, 4957637355), (4972498965, 4972498966), (4972498968, 9930136317), (9930136319, 9930136320)]
private def V_h3r10 : PLift (RootOK F_h3r10 I_h3r10 = true) := ⟨by decide +kernel⟩
private def c_h3w11 : PLift ((go 2 F_h3r10 (pp F_h3r10) (ps F_h3r10) 259 0 I_h3r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n9 : Ext F_h3r10 259 0 2 :=
  (runD V_h3r10.down c_h3w11.down (by decide) (by decide))
private def F_h3r11 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (257, 3)]
private def I_h3r11 : List (ℕ × ℕ) := [(0, 1), (3, 1274112949992), (1274112949994, 1274112949995), (1277932234005, 1277932234006), (1277932234008, 2552045183997), (2552045183999, 2552045184000)]
private def V_h3r11 : PLift (RootOK F_h3r11 I_h3r11 = true) := ⟨by decide +kernel⟩
private def c_h3w12 : PLift ((go 2 F_h3r11 (pp F_h3r11) (ps F_h3r11) 259 0 I_h3r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n10 : Ext F_h3r11 259 0 2 :=
  (runD V_h3r11.down c_h3w12.down (by decide) (by decide))
private def F_h3r12 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (257, 4)]
private def I_h3r12 : List (ℕ × ℕ) := [(0, 1), (3, 327447028298472), (327447028298474, 327447028298475), (328428584139285, 328428584139286), (328428584139288, 655875612437757), (655875612437759, 655875612437760)]
private def V_h3r12 : PLift (RootOK F_h3r12 I_h3r12 = true) := ⟨by decide +kernel⟩
private def c_h3w13 : PLift ((go 2 F_h3r12 (pp F_h3r12) (ps F_h3r12) 259 0 I_h3r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n11 : Ext F_h3r12 259 0 2 :=
  (runD V_h3r12.down c_h3w13.down (by decide) (by decide))
private def c_h3w14 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 259 263 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r13 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (263, 1)]
private def I_h3r13 : List (ℕ × ℕ) := [(0, 1), (3, 19736682), (19736684, 19736685), (19799955, 19799956), (19799958, 39536637), (39536639, 39536640)]
private def V_h3r13 : PLift (RootOK F_h3r13 I_h3r13 = true) := ⟨by decide +kernel⟩
private def c_h3w15 : PLift ((go 2 F_h3r13 (pp F_h3r13) (ps F_h3r13) 265 0 I_h3r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n12 : Ext F_h3r13 265 0 2 :=
  (runD V_h3r13.down c_h3w15.down (by decide) (by decide))
private def F_h3r14 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (263, 2)]
private def I_h3r14 : List (ℕ × ℕ) := [(0, 1), (3, 5190897912), (5190897914, 5190897915), (5207388165, 5207388166), (5207388168, 10398286077), (10398286079, 10398286080)]
private def V_h3r14 : PLift (RootOK F_h3r14 I_h3r14 = true) := ⟨by decide +kernel⟩
private def c_h3w16 : PLift ((go 2 F_h3r14 (pp F_h3r14) (ps F_h3r14) 265 0 I_h3r14 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n13 : Ext F_h3r14 265 0 2 :=
  (runD V_h3r14.down c_h3w16.down (by decide) (by decide))
private def F_h3r15 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (263, 3)]
private def I_h3r15 : List (ℕ × ℕ) := [(0, 1), (3, 1365206301402), (1365206301404, 1365206301405), (1369543087395, 1369543087396), (1369543087398, 2734749388797), (2734749388799, 2734749388800)]
private def V_h3r15 : PLift (RootOK F_h3r15 I_h3r15 = true) := ⟨by decide +kernel⟩
private def c_h3w17 : PLift ((go 2 F_h3r15 (pp F_h3r15) (ps F_h3r15) 265 0 I_h3r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n14 : Ext F_h3r15 265 0 2 :=
  (runD V_h3r15.down c_h3w17.down (by decide) (by decide))
private def F_h3r16 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (263, 4)]
private def I_h3r16 : List (ℕ × ℕ) := [(0, 1), (3, 359049257419272), (359049257419274, 359049257419275), (360189831984885, 360189831984886), (360189831984888, 719239089404157), (719239089404159, 719239089404160)]
private def V_h3r16 : PLift (RootOK F_h3r16 I_h3r16 = true) := ⟨by decide +kernel⟩
private def c_h3w18 : PLift ((go 2 F_h3r16 (pp F_h3r16) (ps F_h3r16) 265 0 I_h3r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n15 : Ext F_h3r16 265 0 2 :=
  (runD V_h3r16.down c_h3w18.down (by decide) (by decide))
private def c_h3w19 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 265 269 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r17 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (269, 1)]
private def I_h3r17 : List (ℕ × ℕ) := [(0, 1), (3, 20183532), (20183534, 20183535), (20251665, 20251666), (20251668, 40435197), (40435199, 40435200)]
private def V_h3r17 : PLift (RootOK F_h3r17 I_h3r17 = true) := ⟨by decide +kernel⟩
private def c_h3w20 : PLift ((go 2 F_h3r17 (pp F_h3r17) (ps F_h3r17) 271 0 I_h3r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n16 : Ext F_h3r17 271 0 2 :=
  (runD V_h3r17.down c_h3w20.down (by decide) (by decide))
private def F_h3r18 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (269, 2)]
private def I_h3r18 : List (ℕ × ℕ) := [(0, 1), (3, 5429520672), (5429520674, 5429520675), (5447697885, 5447697886), (5447697888, 10877218557), (10877218559, 10877218560)]
private def V_h3r18 : PLift (RootOK F_h3r18 I_h3r18 = true) := ⟨by decide +kernel⟩
private def c_h3w21 : PLift ((go 2 F_h3r18 (pp F_h3r18) (ps F_h3r18) 271 0 I_h3r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n17 : Ext F_h3r18 271 0 2 :=
  (runD V_h3r18.down c_h3w21.down (by decide) (by decide))
private def F_h3r19 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (269, 3)]
private def I_h3r19 : List (ℕ × ℕ) := [(0, 1), (3, 1460541211332), (1460541211334, 1460541211335), (1465430731065, 1465430731066), (1465430731068, 2925971942397), (2925971942399, 2925971942400)]
private def V_h3r19 : PLift (RootOK F_h3r19 I_h3r19 = true) := ⟨by decide +kernel⟩
private def c_h3w22 : PLift ((go 2 F_h3r19 (pp F_h3r19) (ps F_h3r19) 271 0 I_h3r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n18 : Ext F_h3r19 271 0 2 :=
  (runD V_h3r19.down c_h3w22.down (by decide) (by decide))
private def F_h3r20 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (269, 4)]
private def I_h3r20 : List (ℕ × ℕ) := [(0, 1), (3, 392885585998872), (392885585998874, 392885585998875), (394200866656485, 394200866656486), (394200866656488, 787086452655357), (787086452655359, 787086452655360)]
private def V_h3r20 : PLift (RootOK F_h3r20 I_h3r20 = true) := ⟨by decide +kernel⟩
private def c_h3w23 : PLift ((go 2 F_h3r20 (pp F_h3r20) (ps F_h3r20) 271 0 I_h3r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n19 : Ext F_h3r20 271 0 2 :=
  (runD V_h3r20.down c_h3w23.down (by decide) (by decide))
private def F_h3r21 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (271, 1)]
private def I_h3r21 : List (ℕ × ℕ) := [(0, 1), (3, 20332482), (20332484, 20332485), (20402235, 20402236), (20402238, 40734717), (40734719, 40734720)]
private def V_h3r21 : PLift (RootOK F_h3r21 I_h3r21 = true) := ⟨by decide +kernel⟩
private def c_h3w24 : PLift ((go 2 F_h3r21 (pp F_h3r21) (ps F_h3r21) 273 0 I_h3r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n20 : Ext F_h3r21 273 0 2 :=
  (runD V_h3r21.down c_h3w24.down (by decide) (by decide))
private def F_h3r22 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (271, 2)]
private def I_h3r22 : List (ℕ × ℕ) := [(0, 1), (3, 5510253192), (5510253194, 5510253195), (5529005685, 5529005686), (5529005688, 11039258877), (11039258879, 11039258880)]
private def V_h3r22 : PLift (RootOK F_h3r22 I_h3r22 = true) := ⟨by decide +kernel⟩
private def c_h3w25 : PLift ((go 2 F_h3r22 (pp F_h3r22) (ps F_h3r22) 273 0 I_h3r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n21 : Ext F_h3r22 273 0 2 :=
  (runD V_h3r22.down c_h3w25.down (by decide) (by decide))
private def F_h3r23 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (271, 3)]
private def I_h3r23 : List (ℕ × ℕ) := [(0, 1), (3, 1493278765602), (1493278765604, 1493278765605), (1498360540635, 1498360540636), (1498360540638, 2991639306237), (2991639306239, 2991639306240)]
private def V_h3r23 : PLift (RootOK F_h3r23 I_h3r23 = true) := ⟨by decide +kernel⟩
private def c_h3w26 : PLift ((go 2 F_h3r23 (pp F_h3r23) (ps F_h3r23) 273 0 I_h3r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n22 : Ext F_h3r23 273 0 2 :=
  (runD V_h3r23.down c_h3w26.down (by decide) (by decide))
private def F_h3r24 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (271, 4)]
private def I_h3r24 : List (ℕ × ℕ) := [(0, 1), (3, 404678545628712), (404678545628714, 404678545628715), (406055706512085, 406055706512086), (406055706512088, 810734252140797), (810734252140799, 810734252140800)]
private def V_h3r24 : PLift (RootOK F_h3r24 I_h3r24 = true) := ⟨by decide +kernel⟩
private def c_h3w27 : PLift ((go 2 F_h3r24 (pp F_h3r24) (ps F_h3r24) 273 0 I_h3r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n23 : Ext F_h3r24 273 0 2 :=
  (runD V_h3r24.down c_h3w27.down (by decide) (by decide))
private def c_h3w28 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 273 277 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r25 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (277, 1)]
private def I_h3r25 : List (ℕ × ℕ) := [(0, 1), (3, 20779332), (20779334, 20779335), (20853945, 20853946), (20853948, 41633277), (41633279, 41633280)]
private def V_h3r25 : PLift (RootOK F_h3r25 I_h3r25 = true) := ⟨by decide +kernel⟩
private def c_h3w29 : PLift ((go 2 F_h3r25 (pp F_h3r25) (ps F_h3r25) 279 0 I_h3r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n24 : Ext F_h3r25 279 0 2 :=
  (runD V_h3r25.down c_h3w29.down (by decide) (by decide))
private def F_h3r26 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (277, 2)]
private def I_h3r26 : List (ℕ × ℕ) := [(0, 1), (3, 5756025552), (5756025554, 5756025555), (5776542765, 5776542766), (5776542768, 11532568317), (11532568319, 11532568320)]
private def V_h3r26 : PLift (RootOK F_h3r26 I_h3r26 = true) := ⟨by decide +kernel⟩
private def c_h3w30 : PLift ((go 2 F_h3r26 (pp F_h3r26) (ps F_h3r26) 279 0 I_h3r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n25 : Ext F_h3r26 279 0 2 :=
  (runD V_h3r26.down c_h3w30.down (by decide) (by decide))
private def F_h3r27 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (277, 3)]
private def I_h3r27 : List (ℕ × ℕ) := [(0, 1), (3, 1594419228492), (1594419228494, 1594419228495), (1600102345905, 1600102345906), (1600102345908, 3194521574397), (3194521574399, 3194521574400)]
private def V_h3r27 : PLift (RootOK F_h3r27 I_h3r27 = true) := ⟨by decide +kernel⟩
private def c_h3w31 : PLift ((go 2 F_h3r27 (pp F_h3r27) (ps F_h3r27) 279 0 I_h3r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n26 : Ext F_h3r27 279 0 2 :=
  (runD V_h3r27.down c_h3w31.down (by decide) (by decide))
private def F_h3r28 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (277, 4)]
private def I_h3r28 : List (ℕ × ℕ) := [(0, 1), (3, 441654126442872), (441654126442874, 441654126442875), (443228349815685, 443228349815686), (443228349815688, 884882476258557), (884882476258559, 884882476258560)]
private def V_h3r28 : PLift (RootOK F_h3r28 I_h3r28 = true) := ⟨by decide +kernel⟩
private def c_h3w32 : PLift ((go 2 F_h3r28 (pp F_h3r28) (ps F_h3r28) 279 0 I_h3r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n27 : Ext F_h3r28 279 0 2 :=
  (runD V_h3r28.down c_h3w32.down (by decide) (by decide))
private def c_h3w33 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 279 281 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r29 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (281, 1)]
private def I_h3r29 : List (ℕ × ℕ) := [(0, 1), (3, 21077232), (21077234, 21077235), (21155085, 21155086), (21155088, 42232317), (42232319, 42232320)]
private def V_h3r29 : PLift (RootOK F_h3r29 I_h3r29 = true) := ⟨by decide +kernel⟩
private def c_h3w34 : PLift ((go 2 F_h3r29 (pp F_h3r29) (ps F_h3r29) 283 0 I_h3r29 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n28 : Ext F_h3r29 283 0 2 :=
  (runD V_h3r29.down c_h3w34.down (by decide) (by decide))
private def F_h3r30 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (281, 2)]
private def I_h3r30 : List (ℕ × ℕ) := [(0, 1), (3, 5922852792), (5922852794, 5922852795), (5944578885, 5944578886), (5944578888, 11867431677), (11867431679, 11867431680)]
private def V_h3r30 : PLift (RootOK F_h3r30 I_h3r30 = true) := ⟨by decide +kernel⟩
private def c_h3w35 : PLift ((go 2 F_h3r30 (pp F_h3r30) (ps F_h3r30) 283 0 I_h3r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n29 : Ext F_h3r30 283 0 2 :=
  (runD V_h3r30.down c_h3w35.down (by decide) (by decide))
private def F_h3r31 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (281, 3)]
private def I_h3r31 : List (ℕ × ℕ) := [(0, 1), (3, 1664321785152), (1664321785154, 1664321785155), (1670426666685, 1670426666686), (1670426666688, 3334748451837), (3334748451839, 3334748451840)]
private def V_h3r31 : PLift (RootOK F_h3r31 I_h3r31 = true) := ⟨by decide +kernel⟩
private def c_h3w36 : PLift ((go 2 F_h3r31 (pp F_h3r31) (ps F_h3r31) 283 0 I_h3r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n30 : Ext F_h3r31 283 0 2 :=
  (runD V_h3r31.down c_h3w36.down (by decide) (by decide))
private def F_h3r32 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (281, 4)]
private def I_h3r32 : List (ℕ × ℕ) := [(0, 1), (3, 467674421778312), (467674421778314, 467674421778315), (469389893338485, 469389893338486), (469389893338488, 937064315116797), (937064315116799, 937064315116800)]
private def V_h3r32 : PLift (RootOK F_h3r32 I_h3r32 = true) := ⟨by decide +kernel⟩
private def c_h3w37 : PLift ((go 2 F_h3r32 (pp F_h3r32) (ps F_h3r32) 283 0 I_h3r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n31 : Ext F_h3r32 283 0 2 :=
  (runD V_h3r32.down c_h3w37.down (by decide) (by decide))
private def F_h3r33 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (283, 1)]
private def I_h3r33 : List (ℕ × ℕ) := [(0, 1), (3, 21226182), (21226184, 21226185), (21305655, 21305656), (21305658, 42531837), (42531839, 42531840)]
private def V_h3r33 : PLift (RootOK F_h3r33 I_h3r33 = true) := ⟨by decide +kernel⟩
private def c_h3w38 : PLift ((go 2 F_h3r33 (pp F_h3r33) (ps F_h3r33) 285 0 I_h3r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n32 : Ext F_h3r33 285 0 2 :=
  (runD V_h3r33.down c_h3w38.down (by decide) (by decide))
private def F_h3r34 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (283, 2)]
private def I_h3r34 : List (ℕ × ℕ) := [(0, 1), (3, 6007160112), (6007160114, 6007160115), (6029500365, 6029500366), (6029500368, 12036660477), (12036660479, 12036660480)]
private def V_h3r34 : PLift (RootOK F_h3r34 I_h3r34 = true) := ⟨by decide +kernel⟩
private def c_h3w39 : PLift ((go 2 F_h3r34 (pp F_h3r34) (ps F_h3r34) 285 0 I_h3r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n33 : Ext F_h3r34 285 0 2 :=
  (runD V_h3r34.down c_h3w39.down (by decide) (by decide))
private def F_h3r35 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (283, 3)]
private def I_h3r35 : List (ℕ × ℕ) := [(0, 1), (3, 1700026462302), (1700026462304, 1700026462305), (1706348603295, 1706348603296), (1706348603298, 3406375065597), (3406375065599, 3406375065600)]
private def V_h3r35 : PLift (RootOK F_h3r35 I_h3r35 = true) := ⟨by decide +kernel⟩
private def c_h3w40 : PLift ((go 2 F_h3r35 (pp F_h3r35) (ps F_h3r35) 285 0 I_h3r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n34 : Ext F_h3r35 285 0 2 :=
  (runD V_h3r35.down c_h3w40.down (by decide) (by decide))
private def F_h3r36 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (283, 4)]
private def I_h3r36 : List (ℕ × ℕ) := [(0, 1), (3, 481107488982072), (481107488982074, 481107488982075), (482896654732485, 482896654732486), (482896654732488, 964004143714557), (964004143714559, 964004143714560)]
private def V_h3r36 : PLift (RootOK F_h3r36 I_h3r36 = true) := ⟨by decide +kernel⟩
private def c_h3w41 : PLift ((go 2 F_h3r36 (pp F_h3r36) (ps F_h3r36) 285 0 I_h3r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n35 : Ext F_h3r36 285 0 2 :=
  (runD V_h3r36.down c_h3w41.down (by decide) (by decide))
private def c_h3w42 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 285 293 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r37 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (293, 1)]
private def I_h3r37 : List (ℕ × ℕ) := [(0, 1), (3, 21970932), (21970934, 21970935), (22058505, 22058506), (22058508, 44029437), (44029439, 44029440)]
private def V_h3r37 : PLift (RootOK F_h3r37 I_h3r37 = true) := ⟨by decide +kernel⟩
private def c_h3w43 : PLift ((go 2 F_h3r37 (pp F_h3r37) (ps F_h3r37) 295 0 I_h3r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n36 : Ext F_h3r37 295 0 2 :=
  (runD V_h3r37.down c_h3w43.down (by decide) (by decide))
private def F_h3r38 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (293, 2)]
private def I_h3r38 : List (ℕ × ℕ) := [(0, 1), (3, 6437633712), (6437633714, 6437633715), (6463141965, 6463141966), (6463141968, 12900775677), (12900775679, 12900775680)]
private def V_h3r38 : PLift (RootOK F_h3r38 I_h3r38 = true) := ⟨by decide +kernel⟩
private def c_h3w44 : PLift ((go 2 F_h3r38 (pp F_h3r38) (ps F_h3r38) 295 0 I_h3r38 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n37 : Ext F_h3r38 295 0 2 :=
  (runD V_h3r38.down c_h3w44.down (by decide) (by decide))
private def F_h3r39 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (293, 3)]
private def I_h3r39 : List (ℕ × ℕ) := [(0, 1), (3, 1886226828252), (1886226828254, 1886226828255), (1893700595745, 1893700595746), (1893700595748, 3779927423997), (3779927423999, 3779927424000)]
private def V_h3r39 : PLift (RootOK F_h3r39 I_h3r39 = true) := ⟨by decide +kernel⟩
private def c_h3w45 : PLift ((go 2 F_h3r39 (pp F_h3r39) (ps F_h3r39) 295 0 I_h3r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n38 : Ext F_h3r39 295 0 2 :=
  (runD V_h3r39.down c_h3w45.down (by decide) (by decide))
private def F_h3r40 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (293, 4)]
private def I_h3r40 : List (ℕ × ℕ) := [(0, 1), (3, 552664460828472), (552664460828474, 552664460828475), (554854274553285, 554854274553286), (554854274553288, 1107518735381757), (1107518735381759, 1107518735381760)]
private def V_h3r40 : PLift (RootOK F_h3r40 I_h3r40 = true) := ⟨by decide +kernel⟩
private def c_h3w46 : PLift ((go 2 F_h3r40 (pp F_h3r40) (ps F_h3r40) 295 0 I_h3r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n39 : Ext F_h3r40 295 0 2 :=
  (runD V_h3r40.down c_h3w46.down (by decide) (by decide))
private def c_h3w47 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 295 307 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r41 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (307, 1)]
private def I_h3r41 : List (ℕ × ℕ) := [(0, 1), (3, 23013582), (23013584, 23013585), (23112495, 23112496), (23112498, 46126077), (46126079, 46126080)]
private def V_h3r41 : PLift (RootOK F_h3r41 I_h3r41 = true) := ⟨by decide +kernel⟩
private def c_h3w48 : PLift ((go 2 F_h3r41 (pp F_h3r41) (ps F_h3r41) 309 0 I_h3r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n40 : Ext F_h3r41 309 0 2 :=
  (runD V_h3r41.down c_h3w48.down (by decide) (by decide))
private def F_h3r42 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (307, 2)]
private def I_h3r42 : List (ℕ × ℕ) := [(0, 1), (3, 7065320352), (7065320354, 7065320355), (7095535965, 7095535966), (7095535968, 14160856317), (14160856319, 14160856320)]
private def V_h3r42 : PLift (RootOK F_h3r42 I_h3r42 = true) := ⟨by decide +kernel⟩
private def c_h3w49 : PLift ((go 2 F_h3r42 (pp F_h3r42) (ps F_h3r42) 309 0 I_h3r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n41 : Ext F_h3r42 309 0 2 :=
  (runD V_h3r42.down c_h3w49.down (by decide) (by decide))
private def F_h3r43 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (307, 3)]
private def I_h3r43 : List (ℕ × ℕ) := [(0, 1), (3, 2169053498742), (2169053498744, 2169053498745), (2178329541255, 2178329541256), (2178329541258, 4347383039997), (4347383039999, 4347383040000)]
private def V_h3r43 : PLift (RootOK F_h3r43 I_h3r43 = true) := ⟨by decide +kernel⟩
private def c_h3w50 : PLift ((go 2 F_h3r43 (pp F_h3r43) (ps F_h3r43) 309 0 I_h3r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n42 : Ext F_h3r43 309 0 2 :=
  (runD V_h3r43.down c_h3w50.down (by decide) (by decide))
private def F_h3r44 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (307, 4)]
private def I_h3r44 : List (ℕ × ℕ) := [(0, 1), (3, 665899424264472), (665899424264474, 665899424264475), (668747169165285, 668747169165286), (668747169165288, 1334646593429757), (1334646593429759, 1334646593429760)]
private def V_h3r44 : PLift (RootOK F_h3r44 I_h3r44 = true) := ⟨by decide +kernel⟩
private def c_h3w51 : PLift ((go 2 F_h3r44 (pp F_h3r44) (ps F_h3r44) 309 0 I_h3r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n43 : Ext F_h3r44 309 0 2 :=
  (runD V_h3r44.down c_h3w51.down (by decide) (by decide))
private def c_h3w52 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 309 311 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r45 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (311, 1)]
private def I_h3r45 : List (ℕ × ℕ) := [(0, 1), (3, 23311482), (23311484, 23311485), (23413635, 23413636), (23413638, 46725117), (46725119, 46725120)]
private def V_h3r45 : PLift (RootOK F_h3r45 I_h3r45 = true) := ⟨by decide +kernel⟩
private def c_h3w53 : PLift ((go 2 F_h3r45 (pp F_h3r45) (ps F_h3r45) 313 0 I_h3r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n44 : Ext F_h3r45 313 0 2 :=
  (runD V_h3r45.down c_h3w53.down (by decide) (by decide))
private def F_h3r46 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (311, 2)]
private def I_h3r46 : List (ℕ × ℕ) := [(0, 1), (3, 7250021592), (7250021594, 7250021595), (7281640485, 7281640486), (7281640488, 14531662077), (14531662079, 14531662080)]
private def V_h3r46 : PLift (RootOK F_h3r46 I_h3r46 = true) := ⟨by decide +kernel⟩
private def c_h3w54 : PLift ((go 2 F_h3r46 (pp F_h3r46) (ps F_h3r46) 313 0 I_h3r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n45 : Ext F_h3r46 313 0 2 :=
  (runD V_h3r46.down c_h3w54.down (by decide) (by decide))
private def F_h3r47 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (311, 3)]
private def I_h3r47 : List (ℕ × ℕ) := [(0, 1), (3, 2254756865802), (2254756865804, 2254756865805), (2264590190835, 2264590190836), (2264590190838, 4519347056637), (4519347056639, 4519347056640)]
private def V_h3r47 : PLift (RootOK F_h3r47 I_h3r47 = true) := ⟨by decide +kernel⟩
private def c_h3w55 : PLift ((go 2 F_h3r47 (pp F_h3r47) (ps F_h3r47) 313 0 I_h3r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n46 : Ext F_h3r47 313 0 2 :=
  (runD V_h3r47.down c_h3w55.down (by decide) (by decide))
private def F_h3r48 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (311, 4)]
private def I_h3r48 : List (ℕ × ℕ) := [(0, 1), (3, 701229385415112), (701229385415114, 701229385415115), (704287549349685, 704287549349686), (704287549349688, 1405516934764797), (1405516934764799, 1405516934764800)]
private def V_h3r48 : PLift (RootOK F_h3r48 I_h3r48 = true) := ⟨by decide +kernel⟩
private def c_h3w56 : PLift ((go 2 F_h3r48 (pp F_h3r48) (ps F_h3r48) 313 0 I_h3r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n47 : Ext F_h3r48 313 0 2 :=
  (runD V_h3r48.down c_h3w56.down (by decide) (by decide))
private def F_h3r49 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (313, 1)]
private def I_h3r49 : List (ℕ × ℕ) := [(0, 1), (3, 23460432), (23460434, 23460435), (23564205, 23564206), (23564208, 47024637), (47024639, 47024640)]
private def V_h3r49 : PLift (RootOK F_h3r49 I_h3r49 = true) := ⟨by decide +kernel⟩
private def c_h3w57 : PLift ((go 2 F_h3r49 (pp F_h3r49) (ps F_h3r49) 315 0 I_h3r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n48 : Ext F_h3r49 315 0 2 :=
  (runD V_h3r49.down c_h3w57.down (by decide) (by decide))
private def F_h3r50 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (313, 2)]
private def I_h3r50 : List (ℕ × ℕ) := [(0, 1), (3, 7343265912), (7343265914, 7343265915), (7375596165, 7375596166), (7375596168, 14718862077), (14718862079, 14718862080)]
private def V_h3r50 : PLift (RootOK F_h3r50 I_h3r50 = true) := ⟨by decide +kernel⟩
private def c_h3w58 : PLift ((go 2 F_h3r50 (pp F_h3r50) (ps F_h3r50) 315 0 I_h3r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n49 : Ext F_h3r50 315 0 2 :=
  (runD V_h3r50.down c_h3w58.down (by decide) (by decide))
private def F_h3r51 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (313, 3)]
private def I_h3r51 : List (ℕ × ℕ) := [(0, 1), (3, 2298442381152), (2298442381154, 2298442381155), (2308561599645, 2308561599646), (2308561599648, 4607003980797), (4607003980799, 4607003980800)]
private def V_h3r51 : PLift (RootOK F_h3r51 I_h3r51 = true) := ⟨by decide +kernel⟩
private def c_h3w59 : PLift ((go 2 F_h3r51 (pp F_h3r51) (ps F_h3r51) 315 0 I_h3r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n50 : Ext F_h3r51 315 0 2 :=
  (runD V_h3r51.down c_h3w59.down (by decide) (by decide))
private def F_h3r52 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (313, 4)]
private def I_h3r52 : List (ℕ × ℕ) := [(0, 1), (3, 719412465451272), (719412465451274, 719412465451275), (722579780688885, 722579780688886), (722579780688888, 1441992246140157), (1441992246140159, 1441992246140160)]
private def V_h3r52 : PLift (RootOK F_h3r52 I_h3r52 = true) := ⟨by decide +kernel⟩
private def c_h3w60 : PLift ((go 2 F_h3r52 (pp F_h3r52) (ps F_h3r52) 315 0 I_h3r52 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n51 : Ext F_h3r52 315 0 2 :=
  (runD V_h3r52.down c_h3w60.down (by decide) (by decide))
private def c_h3w61 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 315 317 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r53 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (317, 1)]
private def I_h3r53 : List (ℕ × ℕ) := [(0, 1), (3, 23758332), (23758334, 23758335), (23865345, 23865346), (23865348, 47623677), (47623679, 47623680)]
private def V_h3r53 : PLift (RootOK F_h3r53 I_h3r53 = true) := ⟨by decide +kernel⟩
private def c_h3w62 : PLift ((go 2 F_h3r53 (pp F_h3r53) (ps F_h3r53) 319 0 I_h3r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n52 : Ext F_h3r53 319 0 2 :=
  (runD V_h3r53.down c_h3w62.down (by decide) (by decide))
private def F_h3r54 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (317, 2)]
private def I_h3r54 : List (ℕ × ℕ) := [(0, 1), (3, 7531541952), (7531541954, 7531541955), (7565314365, 7565314366), (7565314368, 15096856317), (15096856319, 15096856320)]
private def V_h3r54 : PLift (RootOK F_h3r54 I_h3r54 = true) := ⟨by decide +kernel⟩
private def c_h3w63 : PLift ((go 2 F_h3r54 (pp F_h3r54) (ps F_h3r54) 319 0 I_h3r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n53 : Ext F_h3r54 319 0 2 :=
  (runD V_h3r54.down c_h3w63.down (by decide) (by decide))
private def F_h3r55 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (317, 3)]
private def I_h3r55 : List (ℕ × ℕ) := [(0, 1), (3, 2387498949492), (2387498949494, 2387498949495), (2398204653705, 2398204653706), (2398204653708, 4785703603197), (4785703603199, 4785703603200)]
private def V_h3r55 : PLift (RootOK F_h3r55 I_h3r55 = true) := ⟨by decide +kernel⟩
private def c_h3w64 : PLift ((go 2 F_h3r55 (pp F_h3r55) (ps F_h3r55) 319 0 I_h3r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n54 : Ext F_h3r55 319 0 2 :=
  (runD V_h3r55.down c_h3w64.down (by decide) (by decide))
private def F_h3r56 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (317, 4)]
private def I_h3r56 : List (ℕ × ℕ) := [(0, 1), (3, 756837167139672), (756837167139674, 756837167139675), (760230875224485, 760230875224486), (760230875224488, 1517068042364157), (1517068042364159, 1517068042364160)]
private def V_h3r56 : PLift (RootOK F_h3r56 I_h3r56 = true) := ⟨by decide +kernel⟩
private def c_h3w65 : PLift ((go 2 F_h3r56 (pp F_h3r56) (ps F_h3r56) 319 0 I_h3r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n55 : Ext F_h3r56 319 0 2 :=
  (runD V_h3r56.down c_h3w65.down (by decide) (by decide))
private def c_h3w66 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 319 331 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r57 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (331, 1)]
private def I_h3r57 : List (ℕ × ℕ) := [(0, 1), (3, 24800982), (24800984, 24800985), (24919335, 24919336), (24919338, 49720317), (49720319, 49720320)]
private def V_h3r57 : PLift (RootOK F_h3r57 I_h3r57 = true) := ⟨by decide +kernel⟩
private def c_h3w67 : PLift ((go 2 F_h3r57 (pp F_h3r57) (ps F_h3r57) 333 0 I_h3r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n56 : Ext F_h3r57 333 0 2 :=
  (runD V_h3r57.down c_h3w67.down (by decide) (by decide))
private def F_h3r58 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (331, 2)]
private def I_h3r58 : List (ℕ × ℕ) := [(0, 1), (3, 8209275792), (8209275794, 8209275795), (8248299885, 8248299886), (8248299888, 16457575677), (16457575679, 16457575680)]
private def V_h3r58 : PLift (RootOK F_h3r58 I_h3r58 = true) := ⟨by decide +kernel⟩
private def c_h3w68 : PLift ((go 2 F_h3r58 (pp F_h3r58) (ps F_h3r58) 333 0 I_h3r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n57 : Ext F_h3r58 333 0 2 :=
  (runD V_h3r58.down c_h3w68.down (by decide) (by decide))
private def F_h3r59 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (331, 3)]
private def I_h3r59 : List (ℕ × ℕ) := [(0, 1), (3, 2717270437902), (2717270437904, 2717270437905), (2730187261935, 2730187261936), (2730187261938, 5447457699837), (5447457699839, 5447457699840)]
private def V_h3r59 : PLift (RootOK F_h3r59 I_h3r59 = true) := ⟨by decide +kernel⟩
private def c_h3w69 : PLift ((go 2 F_h3r59 (pp F_h3r59) (ps F_h3r59) 333 0 I_h3r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n58 : Ext F_h3r59 333 0 2 :=
  (runD V_h3r59.down c_h3w69.down (by decide) (by decide))
private def F_h3r60 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (331, 4)]
private def I_h3r60 : List (ℕ × ℕ) := [(0, 1), (3, 899416515096312), (899416515096314, 899416515096315), (903691983700485, 903691983700486), (903691983700488, 1803108498796797), (1803108498796799, 1803108498796800)]
private def V_h3r60 : PLift (RootOK F_h3r60 I_h3r60 = true) := ⟨by decide +kernel⟩
private def c_h3w70 : PLift ((go 2 F_h3r60 (pp F_h3r60) (ps F_h3r60) 333 0 I_h3r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n59 : Ext F_h3r60 333 0 2 :=
  (runD V_h3r60.down c_h3w70.down (by decide) (by decide))
private def c_h3w71 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 333 337 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r61 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (337, 1)]
private def I_h3r61 : List (ℕ × ℕ) := [(0, 1), (3, 25247832), (25247834, 25247835), (25371045, 25371046), (25371048, 50618877), (50618879, 50618880)]
private def V_h3r61 : PLift (RootOK F_h3r61 I_h3r61 = true) := ⟨by decide +kernel⟩
private def c_h3w72 : PLift ((go 2 F_h3r61 (pp F_h3r61) (ps F_h3r61) 339 0 I_h3r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n60 : Ext F_h3r61 339 0 2 :=
  (runD V_h3r61.down c_h3w72.down (by decide) (by decide))
private def F_h3r62 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (337, 2)]
private def I_h3r62 : List (ℕ × ℕ) := [(0, 1), (3, 8508670152), (8508670154, 8508670155), (8550042165, 8550042166), (8550042168, 17058712317), (17058712319, 17058712320)]
private def V_h3r62 : PLift (RootOK F_h3r62 I_h3r62 = true) := ⟨by decide +kernel⟩
private def c_h3w73 : PLift ((go 2 F_h3r62 (pp F_h3r62) (ps F_h3r62) 339 0 I_h3r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n61 : Ext F_h3r62 339 0 2 :=
  (runD V_h3r62.down c_h3w73.down (by decide) (by decide))
private def F_h3r63 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (337, 3)]
private def I_h3r63 : List (ℕ × ℕ) := [(0, 1), (3, 2867421991992), (2867421991994, 2867421991995), (2881364209605, 2881364209606), (2881364209608, 5748786201597), (5748786201599, 5748786201600)]
private def V_h3r63 : PLift (RootOK F_h3r63 I_h3r63 = true) := ⟨by decide +kernel⟩
private def c_h3w74 : PLift ((go 2 F_h3r63 (pp F_h3r63) (ps F_h3r63) 339 0 I_h3r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n62 : Ext F_h3r63 339 0 2 :=
  (runD V_h3r63.down c_h3w74.down (by decide) (by decide))
private def F_h3r64 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (337, 4)]
private def I_h3r64 : List (ℕ × ℕ) := [(0, 1), (3, 966321211452072), (966321211452074, 966321211452075), (971019738636885, 971019738636886), (971019738636888, 1937340950088957), (1937340950088959, 1937340950088960)]
private def V_h3r64 : PLift (RootOK F_h3r64 I_h3r64 = true) := ⟨by decide +kernel⟩
private def c_h3w75 : PLift ((go 2 F_h3r64 (pp F_h3r64) (ps F_h3r64) 339 0 I_h3r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n63 : Ext F_h3r64 339 0 2 :=
  (runD V_h3r64.down c_h3w75.down (by decide) (by decide))
private def c_h3w76 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 339 347 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r65 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (347, 1)]
private def I_h3r65 : List (ℕ × ℕ) := [(0, 1), (3, 25992582), (25992584, 25992585), (26123895, 26123896), (26123898, 52116477), (52116479, 52116480)]
private def V_h3r65 : PLift (RootOK F_h3r65 I_h3r65 = true) := ⟨by decide +kernel⟩
private def c_h3w77 : PLift ((go 2 F_h3r65 (pp F_h3r65) (ps F_h3r65) 349 0 I_h3r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n64 : Ext F_h3r65 349 0 2 :=
  (runD V_h3r65.down c_h3w77.down (by decide) (by decide))
private def F_h3r66 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (347, 2)]
private def I_h3r66 : List (ℕ × ℕ) := [(0, 1), (3, 9019576752), (9019576754, 9019576755), (9064991565, 9064991566), (9064991568, 18084568317), (18084568319, 18084568320)]
private def V_h3r66 : PLift (RootOK F_h3r66 I_h3r66 = true) := ⟨by decide +kernel⟩
private def c_h3w78 : PLift ((go 2 F_h3r66 (pp F_h3r66) (ps F_h3r66) 349 0 I_h3r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n65 : Ext F_h3r66 349 0 2 :=
  (runD V_h3r66.down c_h3w78.down (by decide) (by decide))
private def F_h3r67 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (347, 3)]
private def I_h3r67 : List (ℕ × ℕ) := [(0, 1), (3, 3129793283742), (3129793283744, 3129793283745), (3145552073055, 3145552073056), (3145552073058, 6275345356797), (6275345356799, 6275345356800)]
private def V_h3r67 : PLift (RootOK F_h3r67 I_h3r67 = true) := ⟨by decide +kernel⟩
private def c_h3w79 : PLift ((go 2 F_h3r67 (pp F_h3r67) (ps F_h3r67) 349 0 I_h3r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n66 : Ext F_h3r67 349 0 2 :=
  (runD V_h3r67.down c_h3w79.down (by decide) (by decide))
private def F_h3r68 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (347, 4)]
private def I_h3r68 : List (ℕ × ℕ) := [(0, 1), (3, 1086038269609272), (1086038269609274, 1086038269609275), (1091506569350085, 1091506569350086), (1091506569350088, 2177544838959357), (2177544838959359, 2177544838959360)]
private def V_h3r68 : PLift (RootOK F_h3r68 I_h3r68 = true) := ⟨by decide +kernel⟩
private def c_h3w80 : PLift ((go 2 F_h3r68 (pp F_h3r68) (ps F_h3r68) 349 0 I_h3r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n67 : Ext F_h3r68 349 0 2 :=
  (runD V_h3r68.down c_h3w80.down (by decide) (by decide))
private def F_h3r69 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (349, 1)]
private def I_h3r69 : List (ℕ × ℕ) := [(0, 1), (3, 26141532), (26141534, 26141535), (26274465, 26274466), (26274468, 52415997), (52415999, 52416000)]
private def V_h3r69 : PLift (RootOK F_h3r69 I_h3r69 = true) := ⟨by decide +kernel⟩
private def c_h3w81 : PLift ((go 2 F_h3r69 (pp F_h3r69) (ps F_h3r69) 351 0 I_h3r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n68 : Ext F_h3r69 351 0 2 :=
  (runD V_h3r69.down c_h3w81.down (by decide) (by decide))
private def F_h3r70 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (349, 2)]
private def I_h3r70 : List (ℕ × ℕ) := [(0, 1), (3, 9123545472), (9123545474, 9123545475), (9169788285, 9169788286), (9169788288, 18293333757), (18293333759, 18293333760)]
private def V_h3r70 : PLift (RootOK F_h3r70 I_h3r70 = true) := ⟨by decide +kernel⟩
private def c_h3w82 : PLift ((go 2 F_h3r70 (pp F_h3r70) (ps F_h3r70) 351 0 I_h3r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n69 : Ext F_h3r70 351 0 2 :=
  (runD V_h3r70.down c_h3w82.down (by decide) (by decide))
private def F_h3r71 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (349, 3)]
private def I_h3r71 : List (ℕ × ℕ) := [(0, 1), (3, 3184117520532), (3184117520534, 3184117520535), (3200256111465, 3200256111466), (3200256111468, 6384373631997), (6384373631999, 6384373632000)]
private def V_h3r71 : PLift (RootOK F_h3r71 I_h3r71 = true) := ⟨by decide +kernel⟩
private def c_h3w83 : PLift ((go 2 F_h3r71 (pp F_h3r71) (ps F_h3r71) 351 0 I_h3r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n70 : Ext F_h3r71 351 0 2 :=
  (runD V_h3r71.down c_h3w83.down (by decide) (by decide))
private def F_h3r72 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (349, 4)]
private def I_h3r72 : List (ℕ × ℕ) := [(0, 1), (3, 1111257014816472), (1111257014816474, 1111257014816475), (1116889382901285, 1116889382901286), (1116889382901288, 2228146397717757), (2228146397717759, 2228146397717760)]
private def V_h3r72 : PLift (RootOK F_h3r72 I_h3r72 = true) := ⟨by decide +kernel⟩
private def c_h3w84 : PLift ((go 2 F_h3r72 (pp F_h3r72) (ps F_h3r72) 351 0 I_h3r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n71 : Ext F_h3r72 351 0 2 :=
  (runD V_h3r72.down c_h3w84.down (by decide) (by decide))
private def c_h3w85 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 351 353 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r73 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (353, 1)]
private def I_h3r73 : List (ℕ × ℕ) := [(0, 1), (3, 26439432), (26439434, 26439435), (26575605, 26575606), (26575608, 53015037), (53015039, 53015040)]
private def V_h3r73 : PLift (RootOK F_h3r73 I_h3r73 = true) := ⟨by decide +kernel⟩
private def c_h3w86 : PLift ((go 2 F_h3r73 (pp F_h3r73) (ps F_h3r73) 355 0 I_h3r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n72 : Ext F_h3r73 355 0 2 :=
  (runD V_h3r73.down c_h3w86.down (by decide) (by decide))
private def F_h3r74 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (353, 2)]
private def I_h3r74 : List (ℕ × ℕ) := [(0, 1), (3, 9333270312), (9333270314, 9333270315), (9381188565, 9381188566), (9381188568, 18714458877), (18714458879, 18714458880)]
private def V_h3r74 : PLift (RootOK F_h3r74 I_h3r74 = true) := ⟨by decide +kernel⟩
private def c_h3w87 : PLift ((go 2 F_h3r74 (pp F_h3r74) (ps F_h3r74) 355 0 I_h3r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n73 : Ext F_h3r74 355 0 2 :=
  (runD V_h3r74.down c_h3w87.down (by decide) (by decide))
private def F_h3r75 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (353, 3)]
private def I_h3r75 : List (ℕ × ℕ) := [(0, 1), (3, 3294644570952), (3294644570954, 3294644570955), (3311559563445, 3311559563446), (3311559563448, 6606204134397), (6606204134399, 6606204134400)]
private def V_h3r75 : PLift (RootOK F_h3r75 I_h3r75 = true) := ⟨by decide +kernel⟩
private def c_h3w88 : PLift ((go 2 F_h3r75 (pp F_h3r75) (ps F_h3r75) 355 0 I_h3r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n74 : Ext F_h3r75 355 0 2 :=
  (runD V_h3r75.down c_h3w88.down (by decide) (by decide))
private def F_h3r76 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (353, 4)]
private def I_h3r76 : List (ℕ × ℕ) := [(0, 1), (3, 1163009533696872), (1163009533696874, 1163009533696875), (1168980525896085, 1168980525896086), (1168980525896088, 2331990059592957), (2331990059592959, 2331990059592960)]
private def V_h3r76 : PLift (RootOK F_h3r76 I_h3r76 = true) := ⟨by decide +kernel⟩
private def c_h3w89 : PLift ((go 2 F_h3r76 (pp F_h3r76) (ps F_h3r76) 355 0 I_h3r76 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n75 : Ext F_h3r76 355 0 2 :=
  (runD V_h3r76.down c_h3w89.down (by decide) (by decide))
private def c_h3w90 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 355 359 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r77 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (359, 1)]
private def I_h3r77 : List (ℕ × ℕ) := [(0, 1), (3, 26886282), (26886284, 26886285), (27027315, 27027316), (27027318, 53913597), (53913599, 53913600)]
private def V_h3r77 : PLift (RootOK F_h3r77 I_h3r77 = true) := ⟨by decide +kernel⟩
private def c_h3w91 : PLift ((go 2 F_h3r77 (pp F_h3r77) (ps F_h3r77) 361 0 I_h3r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n76 : Ext F_h3r77 361 0 2 :=
  (runD V_h3r77.down c_h3w91.down (by decide) (by decide))
private def F_h3r78 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (359, 2)]
private def I_h3r78 : List (ℕ × ℕ) := [(0, 1), (3, 9652326072), (9652326074, 9652326075), (9702806085, 9702806086), (9702806088, 19355132157), (19355132159, 19355132160)]
private def V_h3r78 : PLift (RootOK F_h3r78 I_h3r78 = true) := ⟨by decide +kernel⟩
private def c_h3w92 : PLift ((go 2 F_h3r78 (pp F_h3r78) (ps F_h3r78) 361 0 I_h3r78 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n77 : Ext F_h3r78 361 0 2 :=
  (runD V_h3r78.down c_h3w92.down (by decide) (by decide))
private def F_h3r79 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (359, 3)]
private def I_h3r79 : List (ℕ × ℕ) := [(0, 1), (3, 3465185210682), (3465185210684, 3465185210685), (3483307384515, 3483307384516), (3483307384518, 6948492595197), (6948492595199, 6948492595200)]
private def V_h3r79 : PLift (RootOK F_h3r79 I_h3r79 = true) := ⟨by decide +kernel⟩
private def c_h3w93 : PLift ((go 2 F_h3r79 (pp F_h3r79) (ps F_h3r79) 361 0 I_h3r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n78 : Ext F_h3r79 361 0 2 :=
  (runD V_h3r79.down c_h3w93.down (by decide) (by decide))
private def F_h3r80 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (359, 4)]
private def I_h3r80 : List (ℕ × ℕ) := [(0, 1), (3, 1244001490785672), (1244001490785674, 1244001490785675), (1250507351040885, 1250507351040886), (1250507351040888, 2494508841826557), (2494508841826559, 2494508841826560)]
private def V_h3r80 : PLift (RootOK F_h3r80 I_h3r80 = true) := ⟨by decide +kernel⟩
private def c_h3w94 : PLift ((go 2 F_h3r80 (pp F_h3r80) (ps F_h3r80) 361 0 I_h3r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n79 : Ext F_h3r80 361 0 2 :=
  (runD V_h3r80.down c_h3w94.down (by decide) (by decide))
private def c_h3w95 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 361 367 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r81 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (367, 1)]
private def I_h3r81 : List (ℕ × ℕ) := [(0, 1), (3, 27482082), (27482084, 27482085), (27629595, 27629596), (27629598, 55111677), (55111679, 55111680)]
private def V_h3r81 : PLift (RootOK F_h3r81 I_h3r81 = true) := ⟨by decide +kernel⟩
private def c_h3w96 : PLift ((go 2 F_h3r81 (pp F_h3r81) (ps F_h3r81) 369 0 I_h3r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n80 : Ext F_h3r81 369 0 2 :=
  (runD V_h3r81.down c_h3w96.down (by decide) (by decide))
private def F_h3r82 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (367, 2)]
private def I_h3r82 : List (ℕ × ℕ) := [(0, 1), (3, 10086074952), (10086074954, 10086074955), (10140061365, 10140061366), (10140061368, 20226136317), (20226136319, 20226136320)]
private def V_h3r82 : PLift (RootOK F_h3r82 I_h3r82 = true) := ⟨by decide +kernel⟩
private def c_h3w97 : PLift ((go 2 F_h3r82 (pp F_h3r82) (ps F_h3r82) 369 0 I_h3r82 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n81 : Ext F_h3r82 369 0 2 :=
  (runD V_h3r82.down c_h3w97.down (by decide) (by decide))
private def F_h3r83 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (367, 3)]
private def I_h3r83 : List (ℕ × ℕ) := [(0, 1), (3, 3701589658242), (3701589658244, 3701589658245), (3721402520955, 3721402520956), (3721402520958, 7422992179197), (7422992179199, 7422992179200)]
private def V_h3r83 : PLift (RootOK F_h3r83 I_h3r83 = true) := ⟨by decide +kernel⟩
private def c_h3w98 : PLift ((go 2 F_h3r83 (pp F_h3r83) (ps F_h3r83) 369 0 I_h3r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n82 : Ext F_h3r83 369 0 2 :=
  (runD V_h3r83.down c_h3w98.down (by decide) (by decide))
private def F_h3r84 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (367, 4)]
private def I_h3r84 : List (ℕ × ℕ) := [(0, 1), (3, 1358483404725672), (1358483404725674, 1358483404725675), (1365754725190485, 1365754725190486), (1365754725190488, 2724238129916157), (2724238129916159, 2724238129916160)]
private def V_h3r84 : PLift (RootOK F_h3r84 I_h3r84 = true) := ⟨by decide +kernel⟩
private def c_h3w99 : PLift ((go 2 F_h3r84 (pp F_h3r84) (ps F_h3r84) 369 0 I_h3r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n83 : Ext F_h3r84 369 0 2 :=
  (runD V_h3r84.down c_h3w99.down (by decide) (by decide))
private def c_h3w100 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 369 373 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r85 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (373, 1)]
private def I_h3r85 : List (ℕ × ℕ) := [(0, 1), (3, 27928932), (27928934, 27928935), (28081305, 28081306), (28081308, 56010237), (56010239, 56010240)]
private def V_h3r85 : PLift (RootOK F_h3r85 I_h3r85 = true) := ⟨by decide +kernel⟩
private def c_h3w101 : PLift ((go 2 F_h3r85 (pp F_h3r85) (ps F_h3r85) 375 0 I_h3r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n84 : Ext F_h3r85 375 0 2 :=
  (runD V_h3r85.down c_h3w101.down (by decide) (by decide))
private def F_h3r86 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (373, 2)]
private def I_h3r86 : List (ℕ × ℕ) := [(0, 1), (3, 10417642512), (10417642514, 10417642515), (10474326765, 10474326766), (10474326768, 20891969277), (20891969279, 20891969280)]
private def V_h3r86 : PLift (RootOK F_h3r86 I_h3r86 = true) := ⟨by decide +kernel⟩
private def c_h3w102 : PLift ((go 2 F_h3r86 (pp F_h3r86) (ps F_h3r86) 375 0 I_h3r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n85 : Ext F_h3r86 375 0 2 :=
  (runD V_h3r86.down c_h3w102.down (by decide) (by decide))
private def F_h3r87 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (373, 3)]
private def I_h3r87 : List (ℕ × ℕ) := [(0, 1), (3, 3885780807852), (3885780807854, 3885780807855), (3906923883345, 3906923883346), (3906923883348, 7792704691197), (7792704691199, 7792704691200)]
private def V_h3r87 : PLift (RootOK F_h3r87 I_h3r87 = true) := ⟨by decide +kernel⟩
private def c_h3w103 : PLift ((go 2 F_h3r87 (pp F_h3r87) (ps F_h3r87) 375 0 I_h3r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n86 : Ext F_h3r87 375 0 2 :=
  (runD V_h3r87.down c_h3w103.down (by decide) (by decide))
private def F_h3r88 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (373, 4)]
private def I_h3r88 : List (ℕ × ℕ) := [(0, 1), (3, 1449396241479672), (1449396241479674, 1449396241479675), (1457282608487685, 1457282608487686), (1457282608487688, 2906678849967357), (2906678849967359, 2906678849967360)]
private def V_h3r88 : PLift (RootOK F_h3r88 I_h3r88 = true) := ⟨by decide +kernel⟩
private def c_h3w104 : PLift ((go 2 F_h3r88 (pp F_h3r88) (ps F_h3r88) 375 0 I_h3r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n87 : Ext F_h3r88 375 0 2 :=
  (runD V_h3r88.down c_h3w104.down (by decide) (by decide))
private def c_h3w105 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 375 379 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r89 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (379, 1)]
private def I_h3r89 : List (ℕ × ℕ) := [(0, 1), (3, 28375782), (28375784, 28375785), (28533015, 28533016), (28533018, 56908797), (56908799, 56908800)]
private def V_h3r89 : PLift (RootOK F_h3r89 I_h3r89 = true) := ⟨by decide +kernel⟩
private def c_h3w106 : PLift ((go 2 F_h3r89 (pp F_h3r89) (ps F_h3r89) 381 0 I_h3r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n88 : Ext F_h3r89 381 0 2 :=
  (runD V_h3r89.down c_h3w106.down (by decide) (by decide))
private def F_h3r90 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (379, 2)]
private def I_h3r90 : List (ℕ × ℕ) := [(0, 1), (3, 10754572272), (10754572274, 10754572275), (10814012685, 10814012686), (10814012688, 21568584957), (21568584959, 21568584960)]
private def V_h3r90 : PLift (RootOK F_h3r90 I_h3r90 = true) := ⟨by decide +kernel⟩
private def c_h3w107 : PLift ((go 2 F_h3r90 (pp F_h3r90) (ps F_h3r90) 381 0 I_h3r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n89 : Ext F_h3r90 381 0 2 :=
  (runD V_h3r90.down c_h3w107.down (by decide) (by decide))
private def F_h3r91 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (379, 3)]
private def I_h3r91 : List (ℕ × ℕ) := [(0, 1), (3, 4075983041982), (4075983041984, 4075983041985), (4098510807615, 4098510807616), (4098510807618, 8174493849597), (8174493849599, 8174493849600)]
private def V_h3r91 : PLift (RootOK F_h3r91 I_h3r91 = true) := ⟨by decide +kernel⟩
private def c_h3w108 : PLift ((go 2 F_h3r91 (pp F_h3r91) (ps F_h3r91) 381 0 I_h3r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n90 : Ext F_h3r91 381 0 2 :=
  (runD V_h3r91.down c_h3w108.down (by decide) (by decide))
private def F_h3r92 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (379, 4)]
private def I_h3r92 : List (ℕ × ℕ) := [(0, 1), (3, 1544797573062072), (1544797573062074, 1544797573062075), (1553335596086085, 1553335596086086), (1553335596086088, 3098133169148157), (3098133169148159, 3098133169148160)]
private def V_h3r92 : PLift (RootOK F_h3r92 I_h3r92 = true) := ⟨by decide +kernel⟩
private def c_h3w109 : PLift ((go 2 F_h3r92 (pp F_h3r92) (ps F_h3r92) 381 0 I_h3r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n91 : Ext F_h3r92 381 0 2 :=
  (runD V_h3r92.down c_h3w109.down (by decide) (by decide))
private def c_h3w110 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 381 383 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r93 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (383, 1)]
private def I_h3r93 : List (ℕ × ℕ) := [(0, 1), (3, 28673682), (28673684, 28673685), (28834155, 28834156), (28834158, 57507837), (57507839, 57507840)]
private def V_h3r93 : PLift (RootOK F_h3r93 I_h3r93 = true) := ⟨by decide +kernel⟩
private def c_h3w111 : PLift ((go 2 F_h3r93 (pp F_h3r93) (ps F_h3r93) 385 0 I_h3r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n92 : Ext F_h3r93 385 0 2 :=
  (runD V_h3r93.down c_h3w111.down (by decide) (by decide))
private def F_h3r94 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (383, 2)]
private def I_h3r94 : List (ℕ × ℕ) := [(0, 1), (3, 10982171112), (10982171114, 10982171115), (11043481365, 11043481366), (11043481368, 22025652477), (22025652479, 22025652480)]
private def V_h3r94 : PLift (RootOK F_h3r94 I_h3r94 = true) := ⟨by decide +kernel⟩
private def c_h3w112 : PLift ((go 2 F_h3r94 (pp F_h3r94) (ps F_h3r94) 385 0 I_h3r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n93 : Ext F_h3r94 385 0 2 :=
  (runD V_h3r94.down c_h3w112.down (by decide) (by decide))
private def F_h3r95 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (383, 3)]
private def I_h3r95 : List (ℕ × ℕ) := [(0, 1), (3, 4206171686802), (4206171686804, 4206171686805), (4229653362795, 4229653362796), (4229653362798, 8435825049597), (8435825049599, 8435825049600)]
private def V_h3r95 : PLift (RootOK F_h3r95 I_h3r95 = true) := ⟨by decide +kernel⟩
private def c_h3w113 : PLift ((go 2 F_h3r95 (pp F_h3r95) (ps F_h3r95) 385 0 I_h3r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n94 : Ext F_h3r95 385 0 2 :=
  (runD V_h3r95.down c_h3w113.down (by decide) (by decide))
private def F_h3r96 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (383, 4)]
private def I_h3r96 : List (ℕ × ℕ) := [(0, 1), (3, 1610963756196072), (1610963756196074, 1610963756196075), (1619957237950485, 1619957237950486), (1619957237950488, 3230920994146557), (3230920994146559, 3230920994146560)]
private def V_h3r96 : PLift (RootOK F_h3r96 I_h3r96 = true) := ⟨by decide +kernel⟩
private def c_h3w114 : PLift ((go 2 F_h3r96 (pp F_h3r96) (ps F_h3r96) 385 0 I_h3r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n95 : Ext F_h3r96 385 0 2 :=
  (runD V_h3r96.down c_h3w114.down (by decide) (by decide))
private def c_h3w115 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 385 389 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r97 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (389, 1)]
private def I_h3r97 : List (ℕ × ℕ) := [(0, 1), (3, 29120532), (29120534, 29120535), (29285865, 29285866), (29285868, 58406397), (58406399, 58406400)]
private def V_h3r97 : PLift (RootOK F_h3r97 I_h3r97 = true) := ⟨by decide +kernel⟩
private def c_h3w116 : PLift ((go 2 F_h3r97 (pp F_h3r97) (ps F_h3r97) 391 0 I_h3r97 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n96 : Ext F_h3r97 391 0 2 :=
  (runD V_h3r97.down c_h3w116.down (by decide) (by decide))
private def F_h3r98 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (389, 2)]
private def I_h3r98 : List (ℕ × ℕ) := [(0, 1), (3, 11328037872), (11328037874, 11328037875), (11392201485, 11392201486), (11392201488, 22720239357), (22720239359, 22720239360)]
private def V_h3r98 : PLift (RootOK F_h3r98 I_h3r98 = true) := ⟨by decide +kernel⟩
private def c_h3w117 : PLift ((go 2 F_h3r98 (pp F_h3r98) (ps F_h3r98) 391 0 I_h3r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n97 : Ext F_h3r98 391 0 2 :=
  (runD V_h3r98.down c_h3w117.down (by decide) (by decide))
private def F_h3r99 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (389, 3)]
private def I_h3r99 : List (ℕ × ℕ) := [(0, 1), (3, 4406606883132), (4406606883134, 4406606883135), (4431566377665, 4431566377666), (4431566377668, 8838173260797), (8838173260799, 8838173260800)]
private def V_h3r99 : PLift (RootOK F_h3r99 I_h3r99 = true) := ⟨by decide +kernel⟩
private def c_h3w118 : PLift ((go 2 F_h3r99 (pp F_h3r99) (ps F_h3r99) 391 0 I_h3r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n98 : Ext F_h3r99 391 0 2 :=
  (runD V_h3r99.down c_h3w118.down (by decide) (by decide))
private def F_h3r100 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (239, 1), (389, 4)]
private def I_h3r100 : List (ℕ × ℕ) := [(0, 1), (3, 1714170077689272), (1714170077689274, 1714170077689275), (1723879320911685, 1723879320911686), (1723879320911688, 3438049398600957), (3438049398600959, 3438049398600960)]
private def V_h3r100 : PLift (RootOK F_h3r100 I_h3r100 = true) := ⟨by decide +kernel⟩
private def c_h3w119 : PLift ((go 2 F_h3r100 (pp F_h3r100) (ps F_h3r100) 391 0 I_h3r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n99 : Ext F_h3r100 391 0 2 :=
  (runD V_h3r100.down c_h3w119.down (by decide) (by decide))
private def c_h3w120 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 391 401 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w121 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 401 409 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w122 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 409 419 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w123 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 419 421 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w124 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 421 431 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w125 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 431 433 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w126 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 433 439 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w127 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 439 443 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w128 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 443 449 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w129 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 449 457 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w130 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 457 463 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w131 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 463 479 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w132 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 479 503 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w133 : PLift ((go 3 F_h3r4 (pp F_h3r4) (ps F_h3r4) 503 0 I_h3r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n100 : Ext F_h3r4 241 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 241) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n0, h3n1, h3n2, h3n3]) (by decide)) (ext_split (runD V_h3r4.down c_h3w4.down (by decide) (by decide)) (ext_peel (p := 251) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n4, h3n5, h3n6, h3n7]) (by decide)))) (ext_split (ext_split (runD V_h3r4.down c_h3w9.down (by decide) (by decide)) (ext_peel (p := 257) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n8, h3n9, h3n10, h3n11]) (by decide))) (ext_split (runD V_h3r4.down c_h3w14.down (by decide) (by decide)) (ext_peel (p := 263) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n12, h3n13, h3n14, h3n15]) (by decide))))) (ext_split (ext_split (runD V_h3r4.down c_h3w19.down (by decide) (by decide)) (ext_split (ext_peel (p := 269) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n16, h3n17, h3n18, h3n19]) (by decide)) (ext_peel (p := 271) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n20, h3n21, h3n22, h3n23]) (by decide)))) (ext_split (ext_split (runD V_h3r4.down c_h3w28.down (by decide) (by decide)) (ext_peel (p := 277) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n24, h3n25, h3n26, h3n27]) (by decide))) (ext_split (runD V_h3r4.down c_h3w33.down (by decide) (by decide)) (ext_peel (p := 281) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n28, h3n29, h3n30, h3n31]) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 283) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n32, h3n33, h3n34, h3n35]) (by decide)) (ext_split (runD V_h3r4.down c_h3w42.down (by decide) (by decide)) (ext_peel (p := 293) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n36, h3n37, h3n38, h3n39]) (by decide)))) (ext_split (ext_split (runD V_h3r4.down c_h3w47.down (by decide) (by decide)) (ext_peel (p := 307) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n40, h3n41, h3n42, h3n43]) (by decide))) (ext_split (runD V_h3r4.down c_h3w52.down (by decide) (by decide)) (ext_peel (p := 311) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n44, h3n45, h3n46, h3n47]) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 313) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n48, h3n49, h3n50, h3n51]) (by decide)) (runD V_h3r4.down c_h3w61.down (by decide) (by decide))) (ext_split (ext_peel (p := 317) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n52, h3n53, h3n54, h3n55]) (by decide)) (runD V_h3r4.down c_h3w66.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 331) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n56, h3n57, h3n58, h3n59]) (by decide)) (runD V_h3r4.down c_h3w71.down (by decide) (by decide))) (ext_split (ext_peel (p := 337) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n60, h3n61, h3n62, h3n63]) (by decide)) (runD V_h3r4.down c_h3w76.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 347) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n64, h3n65, h3n66, h3n67]) (by decide)) (ext_split (ext_peel (p := 349) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n68, h3n69, h3n70, h3n71]) (by decide)) (runD V_h3r4.down c_h3w85.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 353) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n72, h3n73, h3n74, h3n75]) (by decide)) (runD V_h3r4.down c_h3w90.down (by decide) (by decide))) (ext_split (ext_peel (p := 359) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n76, h3n77, h3n78, h3n79]) (by decide)) (runD V_h3r4.down c_h3w95.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 367) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n80, h3n81, h3n82, h3n83]) (by decide)) (runD V_h3r4.down c_h3w100.down (by decide) (by decide))) (ext_split (ext_peel (p := 373) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n84, h3n85, h3n86, h3n87]) (by decide)) (runD V_h3r4.down c_h3w105.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 379) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n88, h3n89, h3n90, h3n91]) (by decide)) (runD V_h3r4.down c_h3w110.down (by decide) (by decide))) (ext_split (ext_peel (p := 383) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n92, h3n93, h3n94, h3n95]) (by decide)) (runD V_h3r4.down c_h3w115.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 389) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n96, h3n97, h3n98, h3n99]) (by decide)) (ext_split (runD V_h3r4.down c_h3w120.down (by decide) (by decide)) (runD V_h3r4.down c_h3w121.down (by decide) (by decide)))) (ext_split (ext_split (runD V_h3r4.down c_h3w122.down (by decide) (by decide)) (runD V_h3r4.down c_h3w123.down (by decide) (by decide))) (ext_split (runD V_h3r4.down c_h3w124.down (by decide) (by decide)) (runD V_h3r4.down c_h3w125.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_h3r4.down c_h3w126.down (by decide) (by decide)) (runD V_h3r4.down c_h3w127.down (by decide) (by decide))) (ext_split (runD V_h3r4.down c_h3w128.down (by decide) (by decide)) (runD V_h3r4.down c_h3w129.down (by decide) (by decide)))) (ext_split (ext_split (runD V_h3r4.down c_h3w130.down (by decide) (by decide)) (runD V_h3r4.down c_h3w131.down (by decide) (by decide))) (ext_split (runD V_h3r4.down c_h3w132.down (by decide) (by decide)) (runD V_h3r4.down c_h3w133.down (by decide) (by decide))))))))
private lemma k_0 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (239, 1, true)] 241 0 3 (10 ^ 21) :=
  linkI (p := 239) (a := 1) (ex := true) (fun e _ hex => by obtain rfl := hex rfl; exact h3n100)
private def F_h3r101 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1)]
private def I_h3r101 : List (ℕ × ℕ) := [(0, 1), (3, 84360), (84362, 84363), (85365, 85366), (85368, 169725), (169727, 169728)]
private def V_h3r101 : PLift (RootOK F_h3r101 I_h3r101 = true) := ⟨by decide +kernel⟩
private def c_h3w134 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 273 277 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r102 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (277, 1)]
private def I_h3r102 : List (ℕ × ℕ) := [(0, 1), (3, 23538276), (23538278, 23538279), (23646105, 23646106), (23646108, 47184381), (47184383, 47184384)]
private def V_h3r102 : PLift (RootOK F_h3r102 I_h3r102 = true) := ⟨by decide +kernel⟩
private def c_h3w135 : PLift ((go 2 F_h3r102 (pp F_h3r102) (ps F_h3r102) 279 0 I_h3r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n101 : Ext F_h3r102 279 0 2 :=
  (runD V_h3r102.down c_h3w135.down (by decide) (by decide))
private def F_h3r103 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (277, 2)]
private def I_h3r103 : List (ℕ × ℕ) := [(0, 1), (3, 6520273008), (6520273010, 6520273011), (6549971085, 6549971086), (6549971088, 13070244093), (13070244095, 13070244096)]
private def V_h3r103 : PLift (RootOK F_h3r103 I_h3r103 = true) := ⟨by decide +kernel⟩
private def c_h3w136 : PLift ((go 2 F_h3r103 (pp F_h3r103) (ps F_h3r103) 279 0 I_h3r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n102 : Ext F_h3r103 279 0 2 :=
  (runD V_h3r103.down c_h3w136.down (by decide) (by decide))
private def F_h3r104 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (277, 3)]
private def I_h3r104 : List (ℕ × ℕ) := [(0, 1), (3, 1806115793772), (1806115793774, 1806115793775), (1814341990545, 1814341990546), (1814341990548, 3620457784317), (3620457784319, 3620457784320)]
private def V_h3r104 : PLift (RootOK F_h3r104 I_h3r104 = true) := ⟨by decide +kernel⟩
private def c_h3w137 : PLift ((go 2 F_h3r104 (pp F_h3r104) (ps F_h3r104) 279 0 I_h3r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n103 : Ext F_h3r104 279 0 2 :=
  (runD V_h3r104.down c_h3w137.down (by decide) (by decide))
private def F_h3r105 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (277, 4)]
private def I_h3r105 : List (ℕ × ℕ) := [(0, 1), (3, 500294075045400), (500294075045402, 500294075045403), (502572731380965, 502572731380966), (502572731380968, 1002866806426365), (1002866806426367, 1002866806426368)]
private def V_h3r105 : PLift (RootOK F_h3r105 I_h3r105 = true) := ⟨by decide +kernel⟩
private def c_h3w138 : PLift ((go 2 F_h3r105 (pp F_h3r105) (ps F_h3r105) 279 0 I_h3r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n104 : Ext F_h3r105 279 0 2 :=
  (runD V_h3r105.down c_h3w138.down (by decide) (by decide))
private def c_h3w139 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 279 281 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r106 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (281, 1)]
private def I_h3r106 : List (ℕ × ℕ) := [(0, 1), (3, 23875728), (23875730, 23875731), (23987565, 23987566), (23987568, 47863293), (47863295, 47863296)]
private def V_h3r106 : PLift (RootOK F_h3r106 I_h3r106 = true) := ⟨by decide +kernel⟩
private def c_h3w140 : PLift ((go 2 F_h3r106 (pp F_h3r106) (ps F_h3r106) 283 0 I_h3r106 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n105 : Ext F_h3r106 283 0 2 :=
  (runD V_h3r106.down c_h3w140.down (by decide) (by decide))
private def F_h3r107 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (281, 2)]
private def I_h3r107 : List (ℕ × ℕ) := [(0, 1), (3, 6709250136), (6709250138, 6709250139), (6740505765, 6740505766), (6740505768, 13449755901), (13449755903, 13449755904)]
private def V_h3r107 : PLift (RootOK F_h3r107 I_h3r107 = true) := ⟨by decide +kernel⟩
private def c_h3w141 : PLift ((go 2 F_h3r107 (pp F_h3r107) (ps F_h3r107) 283 0 I_h3r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n106 : Ext F_h3r107 283 0 2 :=
  (runD V_h3r107.down c_h3w141.down (by decide) (by decide))
private def F_h3r108 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (281, 3)]
private def I_h3r108 : List (ℕ × ℕ) := [(0, 1), (3, 1885299458784), (1885299458786, 1885299458787), (1894082119965, 1894082119966), (1894082119968, 3779381578749), (3779381578751, 3779381578752)]
private def V_h3r108 : PLift (RootOK F_h3r108 I_h3r108 = true) := ⟨by decide +kernel⟩
private def c_h3w142 : PLift ((go 2 F_h3r108 (pp F_h3r108) (ps F_h3r108) 283 0 I_h3r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n107 : Ext F_h3r108 283 0 2 :=
  (runD V_h3r108.down c_h3w142.down (by decide) (by decide))
private def F_h3r109 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (281, 4)]
private def I_h3r109 : List (ℕ × ℕ) := [(0, 1), (3, 529769148088872), (529769148088874, 529769148088875), (532237075710165, 532237075710166), (532237075710168, 1062006223799037), (1062006223799039, 1062006223799040)]
private def V_h3r109 : PLift (RootOK F_h3r109 I_h3r109 = true) := ⟨by decide +kernel⟩
private def c_h3w143 : PLift ((go 2 F_h3r109 (pp F_h3r109) (ps F_h3r109) 283 0 I_h3r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n108 : Ext F_h3r109 283 0 2 :=
  (runD V_h3r109.down c_h3w143.down (by decide) (by decide))
private def F_h3r110 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (283, 1)]
private def I_h3r110 : List (ℕ × ℕ) := [(0, 1), (3, 24044454), (24044456, 24044457), (24158295, 24158296), (24158298, 48202749), (48202751, 48202752)]
private def V_h3r110 : PLift (RootOK F_h3r110 I_h3r110 = true) := ⟨by decide +kernel⟩
private def c_h3w144 : PLift ((go 2 F_h3r110 (pp F_h3r110) (ps F_h3r110) 285 0 I_h3r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n109 : Ext F_h3r110 285 0 2 :=
  (runD V_h3r110.down c_h3w144.down (by decide) (by decide))
private def F_h3r111 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (283, 2)]
private def I_h3r111 : List (ℕ × ℕ) := [(0, 1), (3, 6804751056), (6804751058, 6804751059), (6836797485, 6836797486), (6836797488, 13641548541), (13641548543, 13641548544)]
private def V_h3r111 : PLift (RootOK F_h3r111 I_h3r111 = true) := ⟨by decide +kernel⟩
private def c_h3w145 : PLift ((go 2 F_h3r111 (pp F_h3r111) (ps F_h3r111) 285 0 I_h3r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n110 : Ext F_h3r111 285 0 2 :=
  (runD V_h3r111.down c_h3w145.down (by decide) (by decide))
private def F_h3r112 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (283, 3)]
private def I_h3r112 : List (ℕ × ℕ) := [(0, 1), (3, 1925744719422), (1925744719424, 1925744719425), (1934813688255, 1934813688256), (1934813688258, 3860558407677), (3860558407679, 3860558407680)]
private def V_h3r112 : PLift (RootOK F_h3r112 I_h3r112 = true) := ⟨by decide +kernel⟩
private def c_h3w146 : PLift ((go 2 F_h3r112 (pp F_h3r112) (ps F_h3r112) 285 0 I_h3r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n111 : Ext F_h3r112 285 0 2 :=
  (runD V_h3r112.down c_h3w146.down (by decide) (by decide))
private def F_h3r113 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (283, 4)]
private def I_h3r113 : List (ℕ × ℕ) := [(0, 1), (3, 544985755767000), (544985755767002, 544985755767003), (547552273776165, 547552273776166), (547552273776168, 1092538029543165), (1092538029543167, 1092538029543168)]
private def V_h3r113 : PLift (RootOK F_h3r113 I_h3r113 = true) := ⟨by decide +kernel⟩
private def c_h3w147 : PLift ((go 2 F_h3r113 (pp F_h3r113) (ps F_h3r113) 285 0 I_h3r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n112 : Ext F_h3r113 285 0 2 :=
  (runD V_h3r113.down c_h3w147.down (by decide) (by decide))
private def c_h3w148 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 285 293 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r114 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (293, 1)]
private def I_h3r114 : List (ℕ × ℕ) := [(0, 1), (3, 24888084), (24888086, 24888087), (25011945, 25011946), (25011948, 49900029), (49900031, 49900032)]
private def V_h3r114 : PLift (RootOK F_h3r114 I_h3r114 = true) := ⟨by decide +kernel⟩
private def c_h3w149 : PLift ((go 2 F_h3r114 (pp F_h3r114) (ps F_h3r114) 295 0 I_h3r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n113 : Ext F_h3r114 295 0 2 :=
  (runD V_h3r114.down c_h3w149.down (by decide) (by decide))
private def F_h3r115 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (293, 2)]
private def I_h3r115 : List (ℕ × ℕ) := [(0, 1), (3, 7292379216), (7292379218, 7292379219), (7328499885, 7328499886), (7328499888, 14620879101), (14620879103, 14620879104)]
private def V_h3r115 : PLift (RootOK F_h3r115 I_h3r115 = true) := ⟨by decide +kernel⟩
private def c_h3w150 : PLift ((go 2 F_h3r115 (pp F_h3r115) (ps F_h3r115) 295 0 I_h3r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n114 : Ext F_h3r115 295 0 2 :=
  (runD V_h3r115.down c_h3w150.down (by decide) (by decide))
private def F_h3r116 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (293, 3)]
private def I_h3r116 : List (ℕ × ℕ) := [(0, 1), (3, 2136667280892), (2136667280894, 2136667280895), (2147250466305, 2147250466306), (2147250466308, 4283917747197), (4283917747199, 4283917747200)]
private def V_h3r116 : PLift (RootOK F_h3r116 I_h3r116 = true) := ⟨by decide +kernel⟩
private def c_h3w151 : PLift ((go 2 F_h3r116 (pp F_h3r116) (ps F_h3r116) 295 0 I_h3r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n115 : Ext F_h3r116 295 0 2 :=
  (runD V_h3r116.down c_h3w151.down (by decide) (by decide))
private def F_h3r117 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (293, 4)]
private def I_h3r117 : List (ℕ × ℕ) := [(0, 1), (3, 626043513471960), (626043513471962, 626043513471963), (629144386627365, 629144386627366), (629144386627368, 1255187900099325), (1255187900099327, 1255187900099328)]
private def V_h3r117 : PLift (RootOK F_h3r117 I_h3r117 = true) := ⟨by decide +kernel⟩
private def c_h3w152 : PLift ((go 2 F_h3r117 (pp F_h3r117) (ps F_h3r117) 295 0 I_h3r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n116 : Ext F_h3r117 295 0 2 :=
  (runD V_h3r117.down c_h3w152.down (by decide) (by decide))
private def c_h3w153 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 295 307 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r118 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (307, 1)]
private def I_h3r118 : List (ℕ × ℕ) := [(0, 1), (3, 26069166), (26069168, 26069169), (26207055, 26207056), (26207058, 52276221), (52276223, 52276224)]
private def V_h3r118 : PLift (RootOK F_h3r118 I_h3r118 = true) := ⟨by decide +kernel⟩
private def c_h3w154 : PLift ((go 2 F_h3r118 (pp F_h3r118) (ps F_h3r118) 309 0 I_h3r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n117 : Ext F_h3r118 309 0 2 :=
  (runD V_h3r118.down c_h3w154.down (by decide) (by decide))
private def F_h3r119 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (307, 2)]
private def I_h3r119 : List (ℕ × ℕ) := [(0, 1), (3, 8003404608), (8003404610, 8003404611), (8045565885, 8045565886), (8045565888, 16048970493), (16048970495, 16048970496)]
private def V_h3r119 : PLift (RootOK F_h3r119 I_h3r119 = true) := ⟨by decide +kernel⟩
private def c_h3w155 : PLift ((go 2 F_h3r119 (pp F_h3r119) (ps F_h3r119) 309 0 I_h3r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n118 : Ext F_h3r119 309 0 2 :=
  (runD V_h3r119.down c_h3w155.down (by decide) (by decide))
private def F_h3r120 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (307, 3)]
private def I_h3r120 : List (ℕ × ℕ) := [(0, 1), (3, 2457045385302), (2457045385304, 2457045385305), (2469988726695, 2469988726696), (2469988726698, 4927034111997), (4927034111999, 4927034112000)]
private def V_h3r120 : PLift (RootOK F_h3r120 I_h3r120 = true) := ⟨by decide +kernel⟩
private def c_h3w156 : PLift ((go 2 F_h3r120 (pp F_h3r120) (ps F_h3r120) 309 0 I_h3r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n119 : Ext F_h3r120 309 0 2 :=
  (runD V_h3r120.down c_h3w156.down (by decide) (by decide))
private def F_h3r121 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (307, 4)]
private def I_h3r121 : List (ℕ × ℕ) := [(0, 1), (3, 754312933458360), (754312933458362, 754312933458363), (758286539095365, 758286539095366), (758286539095368, 1512599472553725), (1512599472553727, 1512599472553728)]
private def V_h3r121 : PLift (RootOK F_h3r121 I_h3r121 = true) := ⟨by decide +kernel⟩
private def c_h3w157 : PLift ((go 2 F_h3r121 (pp F_h3r121) (ps F_h3r121) 309 0 I_h3r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n120 : Ext F_h3r121 309 0 2 :=
  (runD V_h3r121.down c_h3w157.down (by decide) (by decide))
private def c_h3w158 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 309 311 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r122 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (311, 1)]
private def I_h3r122 : List (ℕ × ℕ) := [(0, 1), (3, 26406618), (26406620, 26406621), (26548515, 26548516), (26548518, 52955133), (52955135, 52955136)]
private def V_h3r122 : PLift (RootOK F_h3r122 I_h3r122 = true) := ⟨by decide +kernel⟩
private def c_h3w159 : PLift ((go 2 F_h3r122 (pp F_h3r122) (ps F_h3r122) 313 0 I_h3r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n121 : Ext F_h3r122 313 0 2 :=
  (runD V_h3r122.down c_h3w159.down (by decide) (by decide))
private def F_h3r123 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (311, 2)]
private def I_h3r123 : List (ℕ × ℕ) := [(0, 1), (3, 8212628856), (8212628858, 8212628859), (8256588165, 8256588166), (8256588168, 16469217021), (16469217023, 16469217024)]
private def V_h3r123 : PLift (RootOK F_h3r123 I_h3r123 = true) := ⟨by decide +kernel⟩
private def c_h3w160 : PLift ((go 2 F_h3r123 (pp F_h3r123) (ps F_h3r123) 313 0 I_h3r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n122 : Ext F_h3r123 313 0 2 :=
  (runD V_h3r123.down c_h3w160.down (by decide) (by decide))
private def F_h3r124 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (311, 3)]
private def I_h3r124 : List (ℕ × ℕ) := [(0, 1), (3, 2554127744874), (2554127744876, 2554127744877), (2567798919315, 2567798919316), (2567798919318, 5121926664189), (5121926664191, 5121926664192)]
private def V_h3r124 : PLift (RootOK F_h3r124 I_h3r124 = true) := ⟨by decide +kernel⟩
private def c_h3w161 : PLift ((go 2 F_h3r124 (pp F_h3r124) (ps F_h3r124) 313 0 I_h3r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n123 : Ext F_h3r124 313 0 2 :=
  (runD V_h3r124.down c_h3w161.down (by decide) (by decide))
private def F_h3r125 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (311, 4)]
private def I_h3r125 : List (ℕ × ℕ) := [(0, 1), (3, 794333728826472), (794333728826474, 794333728826475), (798585463906965, 798585463906966), (798585463906968, 1592919192733437), (1592919192733439, 1592919192733440)]
private def V_h3r125 : PLift (RootOK F_h3r125 I_h3r125 = true) := ⟨by decide +kernel⟩
private def c_h3w162 : PLift ((go 2 F_h3r125 (pp F_h3r125) (ps F_h3r125) 313 0 I_h3r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n124 : Ext F_h3r125 313 0 2 :=
  (runD V_h3r125.down c_h3w162.down (by decide) (by decide))
private def F_h3r126 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (313, 1)]
private def I_h3r126 : List (ℕ × ℕ) := [(0, 1), (3, 26575344), (26575346, 26575347), (26719245, 26719246), (26719248, 53294589), (53294591, 53294592)]
private def V_h3r126 : PLift (RootOK F_h3r126 I_h3r126 = true) := ⟨by decide +kernel⟩
private def c_h3w163 : PLift ((go 2 F_h3r126 (pp F_h3r126) (ps F_h3r126) 315 0 I_h3r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n125 : Ext F_h3r126 315 0 2 :=
  (runD V_h3r126.down c_h3w163.down (by decide) (by decide))
private def F_h3r127 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (313, 2)]
private def I_h3r127 : List (ℕ × ℕ) := [(0, 1), (3, 8318253336), (8318253338, 8318253339), (8363123685, 8363123686), (8363123688, 16681377021), (16681377023, 16681377024)]
private def V_h3r127 : PLift (RootOK F_h3r127 I_h3r127 = true) := ⟨by decide +kernel⟩
private def c_h3w164 : PLift ((go 2 F_h3r127 (pp F_h3r127) (ps F_h3r127) 315 0 I_h3r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n126 : Ext F_h3r127 315 0 2 :=
  (runD V_h3r127.down c_h3w164.down (by decide) (by decide))
private def F_h3r128 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (313, 3)]
private def I_h3r128 : List (ℕ × ℕ) := [(0, 1), (3, 2603613464832), (2603613464834, 2603613464835), (2617657713405, 2617657713406), (2617657713408, 5221271178237), (5221271178239, 5221271178240)]
private def V_h3r128 : PLift (RootOK F_h3r128 I_h3r128 = true) := ⟨by decide +kernel⟩
private def c_h3w165 : PLift ((go 2 F_h3r128 (pp F_h3r128) (ps F_h3r128) 315 0 I_h3r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n127 : Ext F_h3r128 315 0 2 :=
  (runD V_h3r128.down c_h3w165.down (by decide) (by decide))
private def F_h3r129 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (313, 4)]
private def I_h3r129 : List (ℕ × ℕ) := [(0, 1), (3, 814931014663080), (814931014663082, 814931014663083), (819326864295765, 819326864295766), (819326864295768, 1634257878958845), (1634257878958847, 1634257878958848)]
private def V_h3r129 : PLift (RootOK F_h3r129 I_h3r129 = true) := ⟨by decide +kernel⟩
private def c_h3w166 : PLift ((go 2 F_h3r129 (pp F_h3r129) (ps F_h3r129) 315 0 I_h3r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n128 : Ext F_h3r129 315 0 2 :=
  (runD V_h3r129.down c_h3w166.down (by decide) (by decide))
private def c_h3w167 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 315 317 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r130 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (317, 1)]
private def I_h3r130 : List (ℕ × ℕ) := [(0, 1), (3, 26912796), (26912798, 26912799), (27060705, 27060706), (27060708, 53973501), (53973503, 53973504)]
private def V_h3r130 : PLift (RootOK F_h3r130 I_h3r130 = true) := ⟨by decide +kernel⟩
private def c_h3w168 : PLift ((go 2 F_h3r130 (pp F_h3r130) (ps F_h3r130) 319 0 I_h3r130 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n129 : Ext F_h3r130 319 0 2 :=
  (runD V_h3r130.down c_h3w168.down (by decide) (by decide))
private def F_h3r131 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (317, 2)]
private def I_h3r131 : List (ℕ × ℕ) := [(0, 1), (3, 8531527008), (8531527010, 8531527011), (8578243485, 8578243486), (8578243488, 17109770493), (17109770495, 17109770496)]
private def V_h3r131 : PLift (RootOK F_h3r131 I_h3r131 = true) := ⟨by decide +kernel⟩
private def c_h3w169 : PLift ((go 2 F_h3r131 (pp F_h3r131) (ps F_h3r131) 319 0 I_h3r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n130 : Ext F_h3r131 319 0 2 :=
  (runD V_h3r131.down c_h3w169.down (by decide) (by decide))
private def F_h3r132 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (317, 3)]
private def I_h3r132 : List (ℕ × ℕ) := [(0, 1), (3, 2704494232212), (2704494232214, 2704494232215), (2719303184745, 2719303184746), (2719303184748, 5423797416957), (5423797416959, 5423797416960)]
private def V_h3r132 : PLift (RootOK F_h3r132 I_h3r132 = true) := ⟨by decide +kernel⟩
private def c_h3w170 : PLift ((go 2 F_h3r132 (pp F_h3r132) (ps F_h3r132) 319 0 I_h3r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n131 : Ext F_h3r132 319 0 2 :=
  (runD V_h3r132.down c_h3w170.down (by decide) (by decide))
private def F_h3r133 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (317, 4)]
private def I_h3r133 : List (ℕ × ℕ) := [(0, 1), (3, 857324671781880), (857324671781882, 857324671781883), (862019109564165, 862019109564166), (862019109564168, 1719343781346045), (1719343781346047, 1719343781346048)]
private def V_h3r133 : PLift (RootOK F_h3r133 I_h3r133 = true) := ⟨by decide +kernel⟩
private def c_h3w171 : PLift ((go 2 F_h3r133 (pp F_h3r133) (ps F_h3r133) 319 0 I_h3r133 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n132 : Ext F_h3r133 319 0 2 :=
  (runD V_h3r133.down c_h3w171.down (by decide) (by decide))
private def c_h3w172 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 319 331 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r134 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (331, 1)]
private def I_h3r134 : List (ℕ × ℕ) := [(0, 1), (3, 28093878), (28093880, 28093881), (28255815, 28255816), (28255818, 56349693), (56349695, 56349696)]
private def V_h3r134 : PLift (RootOK F_h3r134 I_h3r134 = true) := ⟨by decide +kernel⟩
private def c_h3w173 : PLift ((go 2 F_h3r134 (pp F_h3r134) (ps F_h3r134) 333 0 I_h3r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n133 : Ext F_h3r134 333 0 2 :=
  (runD V_h3r134.down c_h3w173.down (by decide) (by decide))
private def F_h3r135 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (331, 2)]
private def I_h3r135 : List (ℕ × ℕ) := [(0, 1), (3, 9299244336), (9299244338, 9299244339), (9352674765, 9352674766), (9352674768, 18651919101), (18651919103, 18651919104)]
private def V_h3r135 : PLift (RootOK F_h3r135 I_h3r135 = true) := ⟨by decide +kernel⟩
private def c_h3w174 : PLift ((go 2 F_h3r135 (pp F_h3r135) (ps F_h3r135) 333 0 I_h3r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n134 : Ext F_h3r135 333 0 2 :=
  (runD V_h3r135.down c_h3w174.down (by decide) (by decide))
private def F_h3r136 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (331, 3)]
private def I_h3r136 : List (ℕ × ℕ) := [(0, 1), (3, 3078050045934), (3078050045936, 3078050045937), (3095735347215, 3095735347216), (3095735347218, 6173785393149), (6173785393151, 6173785393152)]
private def V_h3r136 : PLift (RootOK F_h3r136 I_h3r136 = true) := ⟨by decide +kernel⟩
private def c_h3w175 : PLift ((go 2 F_h3r136 (pp F_h3r136) (ps F_h3r136) 333 0 I_h3r136 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n135 : Ext F_h3r136 333 0 2 :=
  (runD V_h3r136.down c_h3w175.down (by decide) (by decide))
private def F_h3r137 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (331, 4)]
private def I_h3r137 : List (ℕ × ℕ) := [(0, 1), (3, 1018834565374872), (1018834565374874, 1018834565374875), (1024688399928165, 1024688399928166), (1024688399928168, 2043522965303037), (2043522965303039, 2043522965303040)]
private def V_h3r137 : PLift (RootOK F_h3r137 I_h3r137 = true) := ⟨by decide +kernel⟩
private def c_h3w176 : PLift ((go 2 F_h3r137 (pp F_h3r137) (ps F_h3r137) 333 0 I_h3r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n136 : Ext F_h3r137 333 0 2 :=
  (runD V_h3r137.down c_h3w176.down (by decide) (by decide))
private def c_h3w177 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 333 337 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r138 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (337, 1)]
private def I_h3r138 : List (ℕ × ℕ) := [(0, 1), (3, 28600056), (28600058, 28600059), (28768005, 28768006), (28768008, 57368061), (57368063, 57368064)]
private def V_h3r138 : PLift (RootOK F_h3r138 I_h3r138 = true) := ⟨by decide +kernel⟩
private def c_h3w178 : PLift ((go 2 F_h3r138 (pp F_h3r138) (ps F_h3r138) 339 0 I_h3r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n137 : Ext F_h3r138 339 0 2 :=
  (runD V_h3r138.down c_h3w178.down (by decide) (by decide))
private def F_h3r139 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (337, 2)]
private def I_h3r139 : List (ℕ × ℕ) := [(0, 1), (3, 9638389608), (9638389610, 9638389611), (9694817685, 9694817686), (9694817688, 19333207293), (19333207295, 19333207296)]
private def V_h3r139 : PLift (RootOK F_h3r139 I_h3r139 = true) := ⟨by decide +kernel⟩
private def c_h3w179 : PLift ((go 2 F_h3r139 (pp F_h3r139) (ps F_h3r139) 339 0 I_h3r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n138 : Ext F_h3r139 339 0 2 :=
  (runD V_h3r139.down c_h3w179.down (by decide) (by decide))
private def F_h3r140 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (337, 3)]
private def I_h3r140 : List (ℕ × ℕ) := [(0, 1), (3, 3248137468632), (3248137468634, 3248137468635), (3267153559845, 3267153559846), (3267153559848, 6515291028477), (6515291028479, 6515291028480)]
private def V_h3r140 : PLift (RootOK F_h3r140 I_h3r140 = true) := ⟨by decide +kernel⟩
private def c_h3w180 : PLift ((go 2 F_h3r140 (pp F_h3r140) (ps F_h3r140) 339 0 I_h3r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n139 : Ext F_h3r140 339 0 2 :=
  (runD V_h3r140.down c_h3w180.down (by decide) (by decide))
private def F_h3r141 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (337, 4)]
private def I_h3r141 : List (ℕ × ℕ) := [(0, 1), (3, 1094622327099720), (1094622327099722, 1094622327099723), (1101030749667765, 1101030749667766), (1101030749667768, 2195653076767485), (2195653076767487, 2195653076767488)]
private def V_h3r141 : PLift (RootOK F_h3r141 I_h3r141 = true) := ⟨by decide +kernel⟩
private def c_h3w181 : PLift ((go 2 F_h3r141 (pp F_h3r141) (ps F_h3r141) 339 0 I_h3r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n140 : Ext F_h3r141 339 0 2 :=
  (runD V_h3r141.down c_h3w181.down (by decide) (by decide))
private def c_h3w182 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 339 347 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r142 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (347, 1)]
private def I_h3r142 : List (ℕ × ℕ) := [(0, 1), (3, 29443686), (29443688, 29443689), (29621655, 29621656), (29621658, 59065341), (59065343, 59065344)]
private def V_h3r142 : PLift (RootOK F_h3r142 I_h3r142 = true) := ⟨by decide +kernel⟩
private def c_h3w183 : PLift ((go 2 F_h3r142 (pp F_h3r142) (ps F_h3r142) 349 0 I_h3r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n141 : Ext F_h3r142 349 0 2 :=
  (runD V_h3r142.down c_h3w183.down (by decide) (by decide))
private def F_h3r143 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (347, 2)]
private def I_h3r143 : List (ℕ × ℕ) := [(0, 1), (3, 10217129808), (10217129810, 10217129811), (10278714285, 10278714286), (10278714288, 20495844093), (20495844095, 20495844096)]
private def V_h3r143 : PLift (RootOK F_h3r143 I_h3r143 = true) := ⟨by decide +kernel⟩
private def c_h3w184 : PLift ((go 2 F_h3r143 (pp F_h3r143) (ps F_h3r143) 349 0 I_h3r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n142 : Ext F_h3r143 349 0 2 :=
  (runD V_h3r143.down c_h3w184.down (by decide) (by decide))
private def F_h3r144 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (347, 3)]
private def I_h3r144 : List (ℕ × ℕ) := [(0, 1), (3, 3545344214142), (3545344214144, 3545344214145), (3566713856895, 3566713856896), (3566713856898, 7112058071037), (7112058071039, 7112058071040)]
private def V_h3r144 : PLift (RootOK F_h3r144 I_h3r144 = true) := ⟨by decide +kernel⟩
private def c_h3w185 : PLift ((go 2 F_h3r144 (pp F_h3r144) (ps F_h3r144) 349 0 I_h3r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n143 : Ext F_h3r144 349 0 2 :=
  (runD V_h3r144.down c_h3w185.down (by decide) (by decide))
private def F_h3r145 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (347, 4)]
private def I_h3r145 : List (ℕ × ℕ) := [(0, 1), (3, 1230234442478040), (1230234442478042, 1230234442478043), (1237649708342565, 1237649708342566), (1237649708342568, 2467884150820605), (2467884150820607, 2467884150820608)]
private def V_h3r145 : PLift (RootOK F_h3r145 I_h3r145 = true) := ⟨by decide +kernel⟩
private def c_h3w186 : PLift ((go 2 F_h3r145 (pp F_h3r145) (ps F_h3r145) 349 0 I_h3r145 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n144 : Ext F_h3r145 349 0 2 :=
  (runD V_h3r145.down c_h3w186.down (by decide) (by decide))
private def F_h3r146 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (349, 1)]
private def I_h3r146 : List (ℕ × ℕ) := [(0, 1), (3, 29612412), (29612414, 29612415), (29792385, 29792386), (29792388, 59404797), (59404799, 59404800)]
private def V_h3r146 : PLift (RootOK F_h3r146 I_h3r146 = true) := ⟨by decide +kernel⟩
private def c_h3w187 : PLift ((go 2 F_h3r146 (pp F_h3r146) (ps F_h3r146) 351 0 I_h3r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n145 : Ext F_h3r146 351 0 2 :=
  (runD V_h3r146.down c_h3w187.down (by decide) (by decide))
private def F_h3r147 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (349, 2)]
private def I_h3r147 : List (ℕ × ℕ) := [(0, 1), (3, 10334902560), (10334902562, 10334902563), (10397542365, 10397542366), (10397542368, 20732444925), (20732444927, 20732444928)]
private def V_h3r147 : PLift (RootOK F_h3r147 I_h3r147 = true) := ⟨by decide +kernel⟩
private def c_h3w188 : PLift ((go 2 F_h3r147 (pp F_h3r147) (ps F_h3r147) 351 0 I_h3r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n146 : Ext F_h3r147 351 0 2 :=
  (runD V_h3r147.down c_h3w188.down (by decide) (by decide))
private def F_h3r148 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (349, 3)]
private def I_h3r148 : List (ℕ × ℕ) := [(0, 1), (3, 3606881164212), (3606881164214, 3606881164215), (3628742285385, 3628742285386), (3628742285388, 7235623449597), (7235623449599, 7235623449600)]
private def V_h3r148 : PLift (RootOK F_h3r148 I_h3r148 = true) := ⟨by decide +kernel⟩
private def c_h3w189 : PLift ((go 2 F_h3r148 (pp F_h3r148) (ps F_h3r148) 351 0 I_h3r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n147 : Ext F_h3r148 351 0 2 :=
  (runD V_h3r148.down c_h3w189.down (by decide) (by decide))
private def F_h3r149 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (349, 4)]
private def I_h3r149 : List (ℕ × ℕ) := [(0, 1), (3, 1258801526480760), (1258801526480762, 1258801526480763), (1266431057599365, 1266431057599366), (1266431057599368, 2525232584080125), (2525232584080127, 2525232584080128)]
private def V_h3r149 : PLift (RootOK F_h3r149 I_h3r149 = true) := ⟨by decide +kernel⟩
private def c_h3w190 : PLift ((go 2 F_h3r149 (pp F_h3r149) (ps F_h3r149) 351 0 I_h3r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n148 : Ext F_h3r149 351 0 2 :=
  (runD V_h3r149.down c_h3w190.down (by decide) (by decide))
private def c_h3w191 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 351 353 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r150 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (353, 1)]
private def I_h3r150 : List (ℕ × ℕ) := [(0, 1), (3, 29949864), (29949866, 29949867), (30133845, 30133846), (30133848, 60083709), (60083711, 60083712)]
private def V_h3r150 : PLift (RootOK F_h3r150 I_h3r150 = true) := ⟨by decide +kernel⟩
private def c_h3w192 : PLift ((go 2 F_h3r150 (pp F_h3r150) (ps F_h3r150) 355 0 I_h3r150 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n149 : Ext F_h3r150 355 0 2 :=
  (runD V_h3r150.down c_h3w192.down (by decide) (by decide))
private def F_h3r151 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (353, 2)]
private def I_h3r151 : List (ℕ × ℕ) := [(0, 1), (3, 10572472776), (10572472778, 10572472779), (10637247285, 10637247286), (10637247288, 21209720061), (21209720063, 21209720064)]
private def V_h3r151 : PLift (RootOK F_h3r151 I_h3r151 = true) := ⟨by decide +kernel⟩
private def c_h3w193 : PLift ((go 2 F_h3r151 (pp F_h3r151) (ps F_h3r151) 355 0 I_h3r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n150 : Ext F_h3r151 355 0 2 :=
  (runD V_h3r151.down c_h3w193.down (by decide) (by decide))
private def F_h3r152 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (353, 3)]
private def I_h3r152 : List (ℕ × ℕ) := [(0, 1), (3, 3732083060712), (3732083060714, 3732083060715), (3754948291605, 3754948291606), (3754948291608, 7487031352317), (7487031352319, 7487031352320)]
private def V_h3r152 : PLift (RootOK F_h3r152 I_h3r152 = true) := ⟨by decide +kernel⟩
private def c_h3w194 : PLift ((go 2 F_h3r152 (pp F_h3r152) (ps F_h3r152) 355 0 I_h3r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n151 : Ext F_h3r152 355 0 2 :=
  (runD V_h3r152.down c_h3w194.down (by decide) (by decide))
private def F_h3r153 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (353, 4)]
private def I_h3r153 : List (ℕ × ℕ) := [(0, 1), (3, 1317425320602120), (1317425320602122, 1317425320602123), (1325496746936565, 1325496746936566), (1325496746936568, 2642922067538685), (2642922067538687, 2642922067538688)]
private def V_h3r153 : PLift (RootOK F_h3r153 I_h3r153 = true) := ⟨by decide +kernel⟩
private def c_h3w195 : PLift ((go 2 F_h3r153 (pp F_h3r153) (ps F_h3r153) 355 0 I_h3r153 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n152 : Ext F_h3r153 355 0 2 :=
  (runD V_h3r153.down c_h3w195.down (by decide) (by decide))
private def c_h3w196 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 355 359 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r154 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (359, 1)]
private def I_h3r154 : List (ℕ × ℕ) := [(0, 1), (3, 30456042), (30456044, 30456045), (30646035, 30646036), (30646038, 61102077), (61102079, 61102080)]
private def V_h3r154 : PLift (RootOK F_h3r154 I_h3r154 = true) := ⟨by decide +kernel⟩
private def c_h3w197 : PLift ((go 2 F_h3r154 (pp F_h3r154) (ps F_h3r154) 361 0 I_h3r154 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n153 : Ext F_h3r154 361 0 2 :=
  (runD V_h3r154.down c_h3w197.down (by decide) (by decide))
private def F_h3r155 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (359, 2)]
private def I_h3r155 : List (ℕ × ℕ) := [(0, 1), (3, 10933889880), (10933889882, 10933889883), (11001926565, 11001926566), (11001926568, 21935816445), (21935816447, 21935816448)]
private def V_h3r155 : PLift (RootOK F_h3r155 I_h3r155 = true) := ⟨by decide +kernel⟩
private def c_h3w198 : PLift ((go 2 F_h3r155 (pp F_h3r155) (ps F_h3r155) 361 0 I_h3r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n154 : Ext F_h3r155 361 0 2 :=
  (runD V_h3r155.down c_h3w198.down (by decide) (by decide))
private def F_h3r156 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (359, 3)]
private def I_h3r156 : List (ℕ × ℕ) := [(0, 1), (3, 3925266637722), (3925266637724, 3925266637725), (3949691636835, 3949691636836), (3949691636838, 7874958274557), (7874958274559, 7874958274560)]
private def V_h3r156 : PLift (RootOK F_h3r156 I_h3r156 = true) := ⟨by decide +kernel⟩
private def c_h3w199 : PLift ((go 2 F_h3r156 (pp F_h3r156) (ps F_h3r156) 361 0 I_h3r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n155 : Ext F_h3r156 361 0 2 :=
  (runD V_h3r156.down c_h3w199.down (by decide) (by decide))
private def F_h3r157 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 1), (359, 4)]
private def I_h3r157 : List (ℕ × ℕ) := [(0, 1), (3, 1409170723113000), (1409170723113002, 1409170723113003), (1417939297623765, 1417939297623766), (1417939297623768, 2827110020736765), (2827110020736767, 2827110020736768)]
private def V_h3r157 : PLift (RootOK F_h3r157 I_h3r157 = true) := ⟨by decide +kernel⟩
private def c_h3w200 : PLift ((go 2 F_h3r157 (pp F_h3r157) (ps F_h3r157) 361 0 I_h3r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n156 : Ext F_h3r157 361 0 2 :=
  (runD V_h3r157.down c_h3w200.down (by decide) (by decide))
private def c_h3w201 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 361 373 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w202 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 373 379 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w203 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 379 383 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w204 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 383 389 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w205 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 389 397 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w206 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 397 401 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w207 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 401 409 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w208 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 409 419 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w209 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 419 421 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w210 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 421 433 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w211 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 433 443 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w212 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 443 461 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w213 : PLift ((go 3 F_h3r101 (pp F_h3r101) (ps F_h3r101) 461 0 I_h3r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n157 : Ext F_h3r101 273 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_h3r101.down c_h3w134.down (by decide) (by decide)) (ext_peel (p := 277) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n101, h3n102, h3n103, h3n104]) (by decide))) (ext_split (runD V_h3r101.down c_h3w139.down (by decide) (by decide)) (ext_peel (p := 281) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n105, h3n106, h3n107, h3n108]) (by decide)))) (ext_split (ext_split (ext_peel (p := 283) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n109, h3n110, h3n111, h3n112]) (by decide)) (runD V_h3r101.down c_h3w148.down (by decide) (by decide))) (ext_split (ext_peel (p := 293) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n113, h3n114, h3n115, h3n116]) (by decide)) (ext_split (runD V_h3r101.down c_h3w153.down (by decide) (by decide)) (ext_peel (p := 307) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n117, h3n118, h3n119, h3n120]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_h3r101.down c_h3w158.down (by decide) (by decide)) (ext_peel (p := 311) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n121, h3n122, h3n123, h3n124]) (by decide))) (ext_split (ext_peel (p := 313) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n125, h3n126, h3n127, h3n128]) (by decide)) (ext_split (runD V_h3r101.down c_h3w167.down (by decide) (by decide)) (ext_peel (p := 317) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n129, h3n130, h3n131, h3n132]) (by decide))))) (ext_split (ext_split (runD V_h3r101.down c_h3w172.down (by decide) (by decide)) (ext_peel (p := 331) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n133, h3n134, h3n135, h3n136]) (by decide))) (ext_split (runD V_h3r101.down c_h3w177.down (by decide) (by decide)) (ext_split (ext_peel (p := 337) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n137, h3n138, h3n139, h3n140]) (by decide)) (runD V_h3r101.down c_h3w182.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 347) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n141, h3n142, h3n143, h3n144]) (by decide)) (ext_peel (p := 349) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n145, h3n146, h3n147, h3n148]) (by decide))) (ext_split (runD V_h3r101.down c_h3w191.down (by decide) (by decide)) (ext_peel (p := 353) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n149, h3n150, h3n151, h3n152]) (by decide)))) (ext_split (ext_split (runD V_h3r101.down c_h3w196.down (by decide) (by decide)) (ext_peel (p := 359) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n153, h3n154, h3n155, h3n156]) (by decide))) (ext_split (runD V_h3r101.down c_h3w201.down (by decide) (by decide)) (ext_split (runD V_h3r101.down c_h3w202.down (by decide) (by decide)) (runD V_h3r101.down c_h3w203.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_h3r101.down c_h3w204.down (by decide) (by decide)) (runD V_h3r101.down c_h3w205.down (by decide) (by decide))) (ext_split (runD V_h3r101.down c_h3w206.down (by decide) (by decide)) (ext_split (runD V_h3r101.down c_h3w207.down (by decide) (by decide)) (runD V_h3r101.down c_h3w208.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r101.down c_h3w209.down (by decide) (by decide)) (runD V_h3r101.down c_h3w210.down (by decide) (by decide))) (ext_split (runD V_h3r101.down c_h3w211.down (by decide) (by decide)) (ext_split (runD V_h3r101.down c_h3w212.down (by decide) (by decide)) (runD V_h3r101.down c_h3w213.down (by decide) (by decide))))))))
private def F_h3r158 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 2)]
private def I_h3r158 : List (ℕ × ℕ) := [(0, 1), (3, 22862994), (22862996, 22862997), (23133915, 23133916), (23133918, 45996909), (45996911, 45996912)]
private def V_h3r158 : PLift (RootOK F_h3r158 I_h3r158 = true) := ⟨by decide +kernel⟩
private def c_h3w214 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 273 281 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w215 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 281 283 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w216 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 283 293 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w217 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 293 307 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w218 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 307 311 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w219 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 311 313 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w220 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 313 317 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w221 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 317 331 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w222 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 331 337 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w223 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 337 347 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w224 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 347 349 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w225 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 349 353 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w226 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 353 359 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w227 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 359 367 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w228 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 367 373 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w229 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 373 379 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w230 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 379 383 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w231 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 383 389 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w232 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 389 401 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w233 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 401 419 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w234 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 419 433 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w235 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 433 457 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w236 : PLift ((go 3 F_h3r158 (pp F_h3r158) (ps F_h3r158) 457 0 I_h3r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n158 : Ext F_h3r158 273 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (runD V_h3r158.down c_h3w214.down (by decide) (by decide)) (runD V_h3r158.down c_h3w215.down (by decide) (by decide))) (ext_split (runD V_h3r158.down c_h3w216.down (by decide) (by decide)) (ext_split (runD V_h3r158.down c_h3w217.down (by decide) (by decide)) (runD V_h3r158.down c_h3w218.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r158.down c_h3w219.down (by decide) (by decide)) (ext_split (runD V_h3r158.down c_h3w220.down (by decide) (by decide)) (runD V_h3r158.down c_h3w221.down (by decide) (by decide)))) (ext_split (runD V_h3r158.down c_h3w222.down (by decide) (by decide)) (ext_split (runD V_h3r158.down c_h3w223.down (by decide) (by decide)) (runD V_h3r158.down c_h3w224.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_h3r158.down c_h3w225.down (by decide) (by decide)) (ext_split (runD V_h3r158.down c_h3w226.down (by decide) (by decide)) (runD V_h3r158.down c_h3w227.down (by decide) (by decide)))) (ext_split (runD V_h3r158.down c_h3w228.down (by decide) (by decide)) (ext_split (runD V_h3r158.down c_h3w229.down (by decide) (by decide)) (runD V_h3r158.down c_h3w230.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r158.down c_h3w231.down (by decide) (by decide)) (ext_split (runD V_h3r158.down c_h3w232.down (by decide) (by decide)) (runD V_h3r158.down c_h3w233.down (by decide) (by decide)))) (ext_split (runD V_h3r158.down c_h3w234.down (by decide) (by decide)) (ext_split (runD V_h3r158.down c_h3w235.down (by decide) (by decide)) (runD V_h3r158.down c_h3w236.down (by decide) (by decide)))))))
private def F_h3r159 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 3)]
private def I_h3r159 : List (ℕ × ℕ) := [(0, 1), (3, 6195872808), (6195872810, 6195872811), (6269290965, 6269290966), (6269290968, 12465163773), (12465163775, 12465163776)]
private def V_h3r159 : PLift (RootOK F_h3r159 I_h3r159 = true) := ⟨by decide +kernel⟩
private def c_h3w237 : PLift ((go 3 F_h3r159 (pp F_h3r159) (ps F_h3r159) 273 283 I_h3r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w238 : PLift ((go 3 F_h3r159 (pp F_h3r159) (ps F_h3r159) 283 307 I_h3r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w239 : PLift ((go 3 F_h3r159 (pp F_h3r159) (ps F_h3r159) 307 313 I_h3r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w240 : PLift ((go 3 F_h3r159 (pp F_h3r159) (ps F_h3r159) 313 331 I_h3r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w241 : PLift ((go 3 F_h3r159 (pp F_h3r159) (ps F_h3r159) 331 347 I_h3r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w242 : PLift ((go 3 F_h3r159 (pp F_h3r159) (ps F_h3r159) 347 353 I_h3r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w243 : PLift ((go 3 F_h3r159 (pp F_h3r159) (ps F_h3r159) 353 367 I_h3r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w244 : PLift ((go 3 F_h3r159 (pp F_h3r159) (ps F_h3r159) 367 383 I_h3r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w245 : PLift ((go 3 F_h3r159 (pp F_h3r159) (ps F_h3r159) 383 409 I_h3r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w246 : PLift ((go 3 F_h3r159 (pp F_h3r159) (ps F_h3r159) 409 443 I_h3r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w247 : PLift ((go 3 F_h3r159 (pp F_h3r159) (ps F_h3r159) 443 0 I_h3r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n159 : Ext F_h3r159 273 0 3 :=
  (ext_split (ext_split (ext_split (runD V_h3r159.down c_h3w237.down (by decide) (by decide)) (runD V_h3r159.down c_h3w238.down (by decide) (by decide))) (ext_split (runD V_h3r159.down c_h3w239.down (by decide) (by decide)) (ext_split (runD V_h3r159.down c_h3w240.down (by decide) (by decide)) (runD V_h3r159.down c_h3w241.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r159.down c_h3w242.down (by decide) (by decide)) (ext_split (runD V_h3r159.down c_h3w243.down (by decide) (by decide)) (runD V_h3r159.down c_h3w244.down (by decide) (by decide)))) (ext_split (runD V_h3r159.down c_h3w245.down (by decide) (by decide)) (ext_split (runD V_h3r159.down c_h3w246.down (by decide) (by decide)) (runD V_h3r159.down c_h3w247.down (by decide) (by decide))))))
private def F_h3r160 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (271, 4)]
private def I_h3r160 : List (ℕ × ℕ) := [(0, 1), (3, 1679081532402), (1679081532404, 1679081532405), (1698977851515, 1698977851516), (1698977851518, 3378059383917), (3378059383919, 3378059383920)]
private def V_h3r160 : PLift (RootOK F_h3r160 I_h3r160 = true) := ⟨by decide +kernel⟩
private def c_h3w248 : PLift ((go 3 F_h3r160 (pp F_h3r160) (ps F_h3r160) 273 313 I_h3r160 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w249 : PLift ((go 3 F_h3r160 (pp F_h3r160) (ps F_h3r160) 313 359 I_h3r160 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w250 : PLift ((go 3 F_h3r160 (pp F_h3r160) (ps F_h3r160) 359 433 I_h3r160 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w251 : PLift ((go 3 F_h3r160 (pp F_h3r160) (ps F_h3r160) 433 0 I_h3r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n160 : Ext F_h3r160 273 0 3 :=
  (ext_split (ext_split (runD V_h3r160.down c_h3w248.down (by decide) (by decide)) (runD V_h3r160.down c_h3w249.down (by decide) (by decide))) (ext_split (runD V_h3r160.down c_h3w250.down (by decide) (by decide)) (runD V_h3r160.down c_h3w251.down (by decide) (by decide))))
private lemma k_1 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (271, 1, false)] 273 0 3 (10 ^ 21) :=
  linkI (p := 271) (a := 1) (ex := false) (fun e hae _ => ext_from (E := 4) (by norm_num) (by decide) (fun e h1 h2 => by interval_cases e; exacts [h3n157, h3n158, h3n159, h3n160]) e hae)
private def F_h3r161 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 3)]
private def I_h3r161 : List (ℕ × ℕ) := [(0, 1), (3, 2175956088), (2175956090, 2175956091), (2194879365, 2194879366), (2194879368, 4370835453), (4370835455, 4370835456)]
private def V_h3r161 : PLift (RootOK F_h3r161 I_h3r161 = true) := ⟨by decide +kernel⟩
private def c_h3w252 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 193 233 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r162 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 3), (233, 1)]
private def I_h3r162 : List (ℕ × ℕ) := [(0, 1), (3, 511368604656), (511368604658, 511368604659), (511406892045, 511406892046), (511406892048, 1022775496701), (1022775496703, 1022775496704)]
private def V_h3r162 : PLift (RootOK F_h3r162 I_h3r162 = true) := ⟨by decide +kernel⟩
private def c_h3w253 : PLift ((go 2 F_h3r162 (pp F_h3r162) (ps F_h3r162) 235 30893 I_h3r162 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w254 : PLift ((go 2 F_h3r162 (pp F_h3r162) (ps F_h3r162) 30893 34981 I_h3r162 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w255 : PLift ((go 2 F_h3r162 (pp F_h3r162) (ps F_h3r162) 34981 39233 I_h3r162 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w256 : PLift ((go 2 F_h3r162 (pp F_h3r162) (ps F_h3r162) 39233 43481 I_h3r162 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w257 : PLift ((go 2 F_h3r162 (pp F_h3r162) (ps F_h3r162) 43481 0 I_h3r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n161 : Ext F_h3r162 235 0 2 :=
  (ext_split (ext_split (runD V_h3r162.down c_h3w253.down (by decide) (by decide)) (runD V_h3r162.down c_h3w254.down (by decide) (by decide))) (ext_split (runD V_h3r162.down c_h3w255.down (by decide) (by decide)) (ext_split (runD V_h3r162.down c_h3w256.down (by decide) (by decide)) (runD V_h3r162.down c_h3w257.down (by decide) (by decide)))))
private def F_h3r163 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 3), (233, 2)]
private def I_h3r163 : List (ℕ × ℕ) := [(0, 1), (3, 119153255721000), (119153255721002, 119153255721003), (119157805846485, 119157805846486), (119157805846488, 238311061567485), (238311061567487, 238311061567488)]
private def V_h3r163 : PLift (RootOK F_h3r163 I_h3r163 = true) := ⟨by decide +kernel⟩
private def c_h3w258 : PLift ((go 2 F_h3r163 (pp F_h3r163) (ps F_h3r163) 235 0 I_h3r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n162 : Ext F_h3r163 235 0 2 :=
  (runD V_h3r163.down c_h3w258.down (by decide) (by decide))
private def c_h3w259 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 235 239 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r164 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 3), (239, 1)]
private def I_h3r164 : List (ℕ × ℕ) := [(0, 1), (3, 524424341202), (524424341204, 524424341205), (524576168235, 524576168236), (524576168238, 1049000509437), (1049000509439, 1049000509440)]
private def V_h3r164 : PLift (RootOK F_h3r164 I_h3r164 = true) := ⟨by decide +kernel⟩
private def c_h3w260 : PLift ((go 2 F_h3r164 (pp F_h3r164) (ps F_h3r164) 241 10559 I_h3r164 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w261 : PLift ((go 2 F_h3r164 (pp F_h3r164) (ps F_h3r164) 10559 0 I_h3r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n163 : Ext F_h3r164 241 0 2 :=
  (ext_split (runD V_h3r164.down c_h3w260.down (by decide) (by decide)) (runD V_h3r164.down c_h3w261.down (by decide) (by decide)))
private def F_h3r165 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 3), (239, 2)]
private def I_h3r165 : List (ℕ × ℕ) := [(0, 1), (3, 125341788383448), (125341788383450, 125341788383451), (125373704208165, 125373704208166), (125373704208168, 250715492591613), (250715492591615, 250715492591616)]
private def V_h3r165 : PLift (RootOK F_h3r165 I_h3r165 = true) := ⟨by decide +kernel⟩
private def c_h3w262 : PLift ((go 2 F_h3r165 (pp F_h3r165) (ps F_h3r165) 241 0 I_h3r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n164 : Ext F_h3r165 241 0 2 :=
  (runD V_h3r165.down c_h3w262.down (by decide) (by decide))
private def F_h3r166 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 3), (241, 1)]
private def I_h3r166 : List (ℕ × ℕ) := [(0, 1), (3, 528776253384), (528776253386, 528776253387), (528965926965, 528965926966), (528965926968, 1057742180349), (1057742180351, 1057742180352)]
private def V_h3r166 : PLift (RootOK F_h3r166 I_h3r166 = true) := ⟨by decide +kernel⟩
private def c_h3w263 : PLift ((go 2 F_h3r166 (pp F_h3r166) (ps F_h3r166) 243 9173 I_h3r166 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w264 : PLift ((go 2 F_h3r166 (pp F_h3r166) (ps F_h3r166) 9173 0 I_h3r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n165 : Ext F_h3r166 243 0 2 :=
  (ext_split (runD V_h3r166.down c_h3w263.down (by decide) (by decide)) (runD V_h3r166.down c_h3w264.down (by decide) (by decide)))
private def F_h3r167 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 3), (241, 2)]
private def I_h3r167 : List (ℕ × ℕ) := [(0, 1), (3, 127439447901720), (127439447901722, 127439447901723), (127480788398565, 127480788398566), (127480788398568, 254920236300285), (254920236300287, 254920236300288)]
private def V_h3r167 : PLift (RootOK F_h3r167 I_h3r167 = true) := ⟨by decide +kernel⟩
private def c_h3w265 : PLift ((go 2 F_h3r167 (pp F_h3r167) (ps F_h3r167) 243 0 I_h3r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n166 : Ext F_h3r167 243 0 2 :=
  (runD V_h3r167.down c_h3w265.down (by decide) (by decide))
private def c_h3w266 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 243 257 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w267 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 257 263 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w268 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 263 269 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w269 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 269 271 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w270 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 271 277 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w271 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 277 281 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w272 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 281 283 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w273 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 283 293 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w274 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 293 307 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w275 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 307 311 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w276 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 311 313 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w277 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 313 317 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w278 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 317 331 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w279 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 331 337 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w280 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 337 347 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w281 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 347 349 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w282 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 349 353 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w283 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 353 359 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w284 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 359 367 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w285 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 367 373 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w286 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 373 379 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w287 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 379 383 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w288 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 383 389 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w289 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 389 397 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w290 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 397 401 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w291 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 401 409 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w292 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 409 419 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w293 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 419 421 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w294 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 421 431 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w295 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 431 433 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w296 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 433 439 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w297 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 439 443 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w298 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 443 449 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w299 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 449 457 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w300 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 457 461 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w301 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 461 463 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w302 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 463 479 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w303 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 479 491 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w304 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 491 503 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w305 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 503 521 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w306 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 521 547 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w307 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 547 569 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w308 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 569 593 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w309 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 593 619 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w310 : PLift ((go 3 F_h3r161 (pp F_h3r161) (ps F_h3r161) 619 0 I_h3r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n167 : Ext F_h3r161 193 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_h3r161.down c_h3w252.down (by decide) (by decide)) (ext_split (ext_peel (p := 233) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n161, h3n162]) (by decide)) (runD V_h3r161.down c_h3w259.down (by decide) (by decide)))) (ext_split (ext_peel (p := 239) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n163, h3n164]) (by decide)) (ext_split (ext_peel (p := 241) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n165, h3n166]) (by decide)) (runD V_h3r161.down c_h3w266.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r161.down c_h3w267.down (by decide) (by decide)) (ext_split (runD V_h3r161.down c_h3w268.down (by decide) (by decide)) (runD V_h3r161.down c_h3w269.down (by decide) (by decide)))) (ext_split (runD V_h3r161.down c_h3w270.down (by decide) (by decide)) (ext_split (runD V_h3r161.down c_h3w271.down (by decide) (by decide)) (runD V_h3r161.down c_h3w272.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_h3r161.down c_h3w273.down (by decide) (by decide)) (ext_split (runD V_h3r161.down c_h3w274.down (by decide) (by decide)) (runD V_h3r161.down c_h3w275.down (by decide) (by decide)))) (ext_split (runD V_h3r161.down c_h3w276.down (by decide) (by decide)) (ext_split (runD V_h3r161.down c_h3w277.down (by decide) (by decide)) (runD V_h3r161.down c_h3w278.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r161.down c_h3w279.down (by decide) (by decide)) (ext_split (runD V_h3r161.down c_h3w280.down (by decide) (by decide)) (runD V_h3r161.down c_h3w281.down (by decide) (by decide)))) (ext_split (ext_split (runD V_h3r161.down c_h3w282.down (by decide) (by decide)) (runD V_h3r161.down c_h3w283.down (by decide) (by decide))) (ext_split (runD V_h3r161.down c_h3w284.down (by decide) (by decide)) (runD V_h3r161.down c_h3w285.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_h3r161.down c_h3w286.down (by decide) (by decide)) (ext_split (runD V_h3r161.down c_h3w287.down (by decide) (by decide)) (runD V_h3r161.down c_h3w288.down (by decide) (by decide)))) (ext_split (runD V_h3r161.down c_h3w289.down (by decide) (by decide)) (ext_split (runD V_h3r161.down c_h3w290.down (by decide) (by decide)) (runD V_h3r161.down c_h3w291.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r161.down c_h3w292.down (by decide) (by decide)) (ext_split (runD V_h3r161.down c_h3w293.down (by decide) (by decide)) (runD V_h3r161.down c_h3w294.down (by decide) (by decide)))) (ext_split (runD V_h3r161.down c_h3w295.down (by decide) (by decide)) (ext_split (runD V_h3r161.down c_h3w296.down (by decide) (by decide)) (runD V_h3r161.down c_h3w297.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_h3r161.down c_h3w298.down (by decide) (by decide)) (ext_split (runD V_h3r161.down c_h3w299.down (by decide) (by decide)) (runD V_h3r161.down c_h3w300.down (by decide) (by decide)))) (ext_split (runD V_h3r161.down c_h3w301.down (by decide) (by decide)) (ext_split (runD V_h3r161.down c_h3w302.down (by decide) (by decide)) (runD V_h3r161.down c_h3w303.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r161.down c_h3w304.down (by decide) (by decide)) (ext_split (runD V_h3r161.down c_h3w305.down (by decide) (by decide)) (runD V_h3r161.down c_h3w306.down (by decide) (by decide)))) (ext_split (ext_split (runD V_h3r161.down c_h3w307.down (by decide) (by decide)) (runD V_h3r161.down c_h3w308.down (by decide) (by decide))) (ext_split (runD V_h3r161.down c_h3w309.down (by decide) (by decide)) (runD V_h3r161.down c_h3w310.down (by decide) (by decide))))))))
private def F_h3r168 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 4)]
private def I_h3r168 : List (ℕ × ℕ) := [(0, 1), (3, 415607614002), (415607614004, 415607614005), (419221958715, 419221958716), (419221958718, 834829572717), (834829572719, 834829572720)]
private def V_h3r168 : PLift (RootOK F_h3r168 I_h3r168 = true) := ⟨by decide +kernel⟩
private def c_h3w311 : PLift ((go 3 F_h3r168 (pp F_h3r168) (ps F_h3r168) 193 269 I_h3r168 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w312 : PLift ((go 3 F_h3r168 (pp F_h3r168) (ps F_h3r168) 269 277 I_h3r168 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w313 : PLift ((go 3 F_h3r168 (pp F_h3r168) (ps F_h3r168) 277 283 I_h3r168 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w314 : PLift ((go 3 F_h3r168 (pp F_h3r168) (ps F_h3r168) 283 307 I_h3r168 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w315 : PLift ((go 3 F_h3r168 (pp F_h3r168) (ps F_h3r168) 307 317 I_h3r168 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w316 : PLift ((go 3 F_h3r168 (pp F_h3r168) (ps F_h3r168) 317 347 I_h3r168 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w317 : PLift ((go 3 F_h3r168 (pp F_h3r168) (ps F_h3r168) 347 367 I_h3r168 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w318 : PLift ((go 3 F_h3r168 (pp F_h3r168) (ps F_h3r168) 367 389 I_h3r168 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w319 : PLift ((go 3 F_h3r168 (pp F_h3r168) (ps F_h3r168) 389 419 I_h3r168 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w320 : PLift ((go 3 F_h3r168 (pp F_h3r168) (ps F_h3r168) 419 443 I_h3r168 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w321 : PLift ((go 3 F_h3r168 (pp F_h3r168) (ps F_h3r168) 443 467 I_h3r168 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w322 : PLift ((go 3 F_h3r168 (pp F_h3r168) (ps F_h3r168) 467 521 I_h3r168 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w323 : PLift ((go 3 F_h3r168 (pp F_h3r168) (ps F_h3r168) 521 599 I_h3r168 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w324 : PLift ((go 3 F_h3r168 (pp F_h3r168) (ps F_h3r168) 599 0 I_h3r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n168 : Ext F_h3r168 193 0 3 :=
  (ext_split (ext_split (ext_split (runD V_h3r168.down c_h3w311.down (by decide) (by decide)) (ext_split (runD V_h3r168.down c_h3w312.down (by decide) (by decide)) (runD V_h3r168.down c_h3w313.down (by decide) (by decide)))) (ext_split (ext_split (runD V_h3r168.down c_h3w314.down (by decide) (by decide)) (runD V_h3r168.down c_h3w315.down (by decide) (by decide))) (ext_split (runD V_h3r168.down c_h3w316.down (by decide) (by decide)) (runD V_h3r168.down c_h3w317.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r168.down c_h3w318.down (by decide) (by decide)) (ext_split (runD V_h3r168.down c_h3w319.down (by decide) (by decide)) (runD V_h3r168.down c_h3w320.down (by decide) (by decide)))) (ext_split (ext_split (runD V_h3r168.down c_h3w321.down (by decide) (by decide)) (runD V_h3r168.down c_h3w322.down (by decide) (by decide))) (ext_split (runD V_h3r168.down c_h3w323.down (by decide) (by decide)) (runD V_h3r168.down c_h3w324.down (by decide) (by decide))))))
private def F_h3r169 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 5)]
private def I_h3r169 : List (ℕ × ℕ) := [(0, 1), (3, 79381054275576), (79381054275578, 79381054275579), (80071394114565, 80071394114566), (80071394114568, 159452448390141), (159452448390143, 159452448390144)]
private def V_h3r169 : PLift (RootOK F_h3r169 I_h3r169 = true) := ⟨by decide +kernel⟩
private def c_h3w325 : PLift ((go 3 F_h3r169 (pp F_h3r169) (ps F_h3r169) 193 0 I_h3r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n169 : Ext F_h3r169 193 0 3 :=
  (runD V_h3r169.down c_h3w325.down (by decide) (by decide))
private lemma k_2 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (191, 3, false)] 193 0 3 (10 ^ 21) :=
  linkI (p := 191) (a := 3) (ex := false) (fun e hae _ => ext_from (E := 5) (by norm_num) (by decide) (fun e h1 h2 => by interval_cases e; exacts [h3n167, h3n168, h3n169]) e hae)
private def F_h3r170 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (211, 3)]
private def I_h3r170 : List (ℕ × ℕ) := [(0, 1), (3, 2930638068), (2930638070, 2930638071), (2959088265, 2959088266), (2959088268, 5889726333), (5889726335, 5889726336)]
private def V_h3r170 : PLift (RootOK F_h3r170 I_h3r170 = true) := ⟨by decide +kernel⟩
private def c_h3w326 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 213 227 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w327 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 227 229 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w328 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 229 233 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w329 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 233 239 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w330 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 239 241 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w331 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 241 251 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w332 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 251 257 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w333 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 257 263 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w334 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 263 269 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w335 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 269 271 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w336 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 271 277 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w337 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 277 281 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w338 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 281 283 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w339 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 283 293 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w340 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 293 307 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w341 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 307 311 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w342 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 311 313 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w343 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 313 317 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w344 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 317 331 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w345 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 331 337 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w346 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 337 347 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w347 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 347 349 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w348 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 349 353 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w349 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 353 359 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w350 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 359 367 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w351 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 367 373 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w352 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 373 379 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w353 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 379 383 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w354 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 383 389 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w355 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 389 397 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w356 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 397 409 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w357 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 409 421 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w358 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 421 433 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w359 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 433 443 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w360 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 443 457 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w361 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 457 467 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w362 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 467 491 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w363 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 491 521 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w364 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 521 569 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w365 : PLift ((go 3 F_h3r170 (pp F_h3r170) (ps F_h3r170) 569 0 I_h3r170 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n170 : Ext F_h3r170 213 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_h3r170.down c_h3w326.down (by decide) (by decide)) (runD V_h3r170.down c_h3w327.down (by decide) (by decide))) (ext_split (runD V_h3r170.down c_h3w328.down (by decide) (by decide)) (ext_split (runD V_h3r170.down c_h3w329.down (by decide) (by decide)) (runD V_h3r170.down c_h3w330.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r170.down c_h3w331.down (by decide) (by decide)) (runD V_h3r170.down c_h3w332.down (by decide) (by decide))) (ext_split (runD V_h3r170.down c_h3w333.down (by decide) (by decide)) (ext_split (runD V_h3r170.down c_h3w334.down (by decide) (by decide)) (runD V_h3r170.down c_h3w335.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_h3r170.down c_h3w336.down (by decide) (by decide)) (runD V_h3r170.down c_h3w337.down (by decide) (by decide))) (ext_split (runD V_h3r170.down c_h3w338.down (by decide) (by decide)) (ext_split (runD V_h3r170.down c_h3w339.down (by decide) (by decide)) (runD V_h3r170.down c_h3w340.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r170.down c_h3w341.down (by decide) (by decide)) (runD V_h3r170.down c_h3w342.down (by decide) (by decide))) (ext_split (runD V_h3r170.down c_h3w343.down (by decide) (by decide)) (ext_split (runD V_h3r170.down c_h3w344.down (by decide) (by decide)) (runD V_h3r170.down c_h3w345.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_h3r170.down c_h3w346.down (by decide) (by decide)) (runD V_h3r170.down c_h3w347.down (by decide) (by decide))) (ext_split (runD V_h3r170.down c_h3w348.down (by decide) (by decide)) (ext_split (runD V_h3r170.down c_h3w349.down (by decide) (by decide)) (runD V_h3r170.down c_h3w350.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r170.down c_h3w351.down (by decide) (by decide)) (runD V_h3r170.down c_h3w352.down (by decide) (by decide))) (ext_split (runD V_h3r170.down c_h3w353.down (by decide) (by decide)) (ext_split (runD V_h3r170.down c_h3w354.down (by decide) (by decide)) (runD V_h3r170.down c_h3w355.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_h3r170.down c_h3w356.down (by decide) (by decide)) (runD V_h3r170.down c_h3w357.down (by decide) (by decide))) (ext_split (runD V_h3r170.down c_h3w358.down (by decide) (by decide)) (ext_split (runD V_h3r170.down c_h3w359.down (by decide) (by decide)) (runD V_h3r170.down c_h3w360.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r170.down c_h3w361.down (by decide) (by decide)) (runD V_h3r170.down c_h3w362.down (by decide) (by decide))) (ext_split (runD V_h3r170.down c_h3w363.down (by decide) (by decide)) (ext_split (runD V_h3r170.down c_h3w364.down (by decide) (by decide)) (runD V_h3r170.down c_h3w365.down (by decide) (by decide))))))))
private def F_h3r171 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (211, 4)]
private def I_h3r171 : List (ℕ × ℕ) := [(0, 1), (3, 618364633602), (618364633604, 618364633605), (624367623915, 624367623916), (624367623918, 1242732257517), (1242732257519, 1242732257520)]
private def V_h3r171 : PLift (RootOK F_h3r171 I_h3r171 = true) := ⟨by decide +kernel⟩
private def c_h3w366 : PLift ((go 3 F_h3r171 (pp F_h3r171) (ps F_h3r171) 213 241 I_h3r171 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w367 : PLift ((go 3 F_h3r171 (pp F_h3r171) (ps F_h3r171) 241 257 I_h3r171 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w368 : PLift ((go 3 F_h3r171 (pp F_h3r171) (ps F_h3r171) 257 269 I_h3r171 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w369 : PLift ((go 3 F_h3r171 (pp F_h3r171) (ps F_h3r171) 269 281 I_h3r171 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w370 : PLift ((go 3 F_h3r171 (pp F_h3r171) (ps F_h3r171) 281 307 I_h3r171 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w371 : PLift ((go 3 F_h3r171 (pp F_h3r171) (ps F_h3r171) 307 331 I_h3r171 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w372 : PLift ((go 3 F_h3r171 (pp F_h3r171) (ps F_h3r171) 331 359 I_h3r171 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w373 : PLift ((go 3 F_h3r171 (pp F_h3r171) (ps F_h3r171) 359 389 I_h3r171 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w374 : PLift ((go 3 F_h3r171 (pp F_h3r171) (ps F_h3r171) 389 431 I_h3r171 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w375 : PLift ((go 3 F_h3r171 (pp F_h3r171) (ps F_h3r171) 431 467 I_h3r171 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w376 : PLift ((go 3 F_h3r171 (pp F_h3r171) (ps F_h3r171) 467 577 I_h3r171 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w377 : PLift ((go 3 F_h3r171 (pp F_h3r171) (ps F_h3r171) 577 0 I_h3r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n171 : Ext F_h3r171 213 0 3 :=
  (ext_split (ext_split (ext_split (runD V_h3r171.down c_h3w366.down (by decide) (by decide)) (ext_split (runD V_h3r171.down c_h3w367.down (by decide) (by decide)) (runD V_h3r171.down c_h3w368.down (by decide) (by decide)))) (ext_split (runD V_h3r171.down c_h3w369.down (by decide) (by decide)) (ext_split (runD V_h3r171.down c_h3w370.down (by decide) (by decide)) (runD V_h3r171.down c_h3w371.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r171.down c_h3w372.down (by decide) (by decide)) (ext_split (runD V_h3r171.down c_h3w373.down (by decide) (by decide)) (runD V_h3r171.down c_h3w374.down (by decide) (by decide)))) (ext_split (runD V_h3r171.down c_h3w375.down (by decide) (by decide)) (ext_split (runD V_h3r171.down c_h3w376.down (by decide) (by decide)) (runD V_h3r171.down c_h3w377.down (by decide) (by decide))))))
private lemma k_3 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (211, 3, false)] 213 0 3 (10 ^ 21) :=
  linkI (p := 211) (a := 3) (ex := false) (fun e hae _ => ext_from (E := 4) (by norm_num) (by decide) (fun e h1 h2 => by interval_cases e; exacts [h3n170, h3n171]) e hae)
private def F_h3r172 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2)]
private def I_h3r172 : List (ℕ × ℕ) := [(0, 1), (3, 15506034), (15506036, 15506037), (15664635, 15664636), (15664638, 31170669), (31170671, 31170672)]
private def V_h3r172 : PLift (RootOK F_h3r172 I_h3r172 = true) := ⟨by decide +kernel⟩
private def c_h3w378 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 225 227 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r173 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (227, 1)]
private def I_h3r173 : List (ℕ × ℕ) := [(0, 1), (3, 3551041068), (3551041070, 3551041071), (3555872145, 3555872146), (3555872148, 7106913213), (7106913215, 7106913216)]
private def V_h3r173 : PLift (RootOK F_h3r173 I_h3r173 = true) := ⟨by decide +kernel⟩
private def c_h3w379 : PLift ((go 2 F_h3r173 (pp F_h3r173) (ps F_h3r173) 229 0 I_h3r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n172 : Ext F_h3r173 229 0 2 :=
  (runD V_h3r173.down c_h3w379.down (by decide) (by decide))
private def F_h3r174 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (227, 2)]
private def I_h3r174 : List (ℕ × ℕ) := [(0, 1), (3, 806117493786), (806117493788, 806117493789), (807182976915, 807182976916), (807182976918, 1613300470701), (1613300470703, 1613300470704)]
private def V_h3r174 : PLift (RootOK F_h3r174 I_h3r174 = true) := ⟨by decide +kernel⟩
private def c_h3w380 : PLift ((go 2 F_h3r174 (pp F_h3r174) (ps F_h3r174) 229 0 I_h3r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n173 : Ext F_h3r174 229 0 2 :=
  (runD V_h3r174.down c_h3w380.down (by decide) (by decide))
private def F_h3r175 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (227, 3)]
private def I_h3r175 : List (ℕ × ℕ) := [(0, 1), (3, 182988702260772), (182988702260774, 182988702260775), (183230535759705, 183230535759706), (183230535759708, 366219238020477), (366219238020479, 366219238020480)]
private def V_h3r175 : PLift (RootOK F_h3r175 I_h3r175 = true) := ⟨by decide +kernel⟩
private def c_h3w381 : PLift ((go 2 F_h3r175 (pp F_h3r175) (ps F_h3r175) 229 0 I_h3r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n174 : Ext F_h3r175 229 0 2 :=
  (runD V_h3r175.down c_h3w381.down (by decide) (by decide))
private def F_h3r176 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (229, 1)]
private def I_h3r176 : List (ℕ × ℕ) := [(0, 1), (3, 3582053142), (3582053144, 3582053145), (3587201415, 3587201416), (3587201418, 7169254557), (7169254559, 7169254560)]
private def V_h3r176 : PLift (RootOK F_h3r176 I_h3r176 = true) := ⟨by decide +kernel⟩
private def c_h3w382 : PLift ((go 2 F_h3r176 (pp F_h3r176) (ps F_h3r176) 231 0 I_h3r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n175 : Ext F_h3r176 231 0 2 :=
  (runD V_h3r176.down c_h3w382.down (by decide) (by decide))
private def F_h3r177 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (229, 2)]
private def I_h3r177 : List (ℕ × ℕ) := [(0, 1), (3, 820321340874), (820321340876, 820321340877), (821469124035, 821469124036), (821469124038, 1641790464909), (1641790464911, 1641790464912)]
private def V_h3r177 : PLift (RootOK F_h3r177 I_h3r177 = true) := ⟨by decide +kernel⟩
private def c_h3w383 : PLift ((go 2 F_h3r177 (pp F_h3r177) (ps F_h3r177) 231 0 I_h3r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n176 : Ext F_h3r177 231 0 2 :=
  (runD V_h3r177.down c_h3w383.down (by decide) (by decide))
private def F_h3r178 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (229, 3)]
private def I_h3r178 : List (ℕ × ℕ) := [(0, 1), (3, 187853618231502), (187853618231504, 187853618231505), (188116429404015, 188116429404016), (188116429404018, 375970047635517), (375970047635519, 375970047635520)]
private def V_h3r178 : PLift (RootOK F_h3r178 I_h3r178 = true) := ⟨by decide +kernel⟩
private def c_h3w384 : PLift ((go 2 F_h3r178 (pp F_h3r178) (ps F_h3r178) 231 0 I_h3r178 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n177 : Ext F_h3r178 231 0 2 :=
  (runD V_h3r178.down c_h3w384.down (by decide) (by decide))
private def c_h3w385 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 231 233 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r179 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (233, 1)]
private def I_h3r179 : List (ℕ × ℕ) := [(0, 1), (3, 3644077290), (3644077292, 3644077293), (3649859955, 3649859956), (3649859958, 7293937245), (7293937247, 7293937248)]
private def V_h3r179 : PLift (RootOK F_h3r179 I_h3r179 = true) := ⟨by decide +kernel⟩
private def c_h3w386 : PLift ((go 2 F_h3r179 (pp F_h3r179) (ps F_h3r179) 235 0 I_h3r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n178 : Ext F_h3r179 235 0 2 :=
  (runD V_h3r179.down c_h3w386.down (by decide) (by decide))
private def F_h3r180 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (233, 2)]
private def I_h3r180 : List (ℕ × ℕ) := [(0, 1), (3, 849101179938), (849101179940, 849101179941), (850417369515, 850417369516), (850417369518, 1699518549453), (1699518549455, 1699518549456)]
private def V_h3r180 : PLift (RootOK F_h3r180 I_h3r180 = true) := ⟨by decide +kernel⟩
private def c_h3w387 : PLift ((go 2 F_h3r180 (pp F_h3r180) (ps F_h3r180) 235 0 I_h3r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n179 : Ext F_h3r180 235 0 2 :=
  (runD V_h3r180.down c_h3w387.down (by decide) (by decide))
private def F_h3r181 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (233, 3)]
private def I_h3r181 : List (ℕ × ℕ) := [(0, 1), (3, 197840606096922), (197840606096924, 197840606096925), (198147247096995, 198147247096996), (198147247096998, 395987853193917), (395987853193919, 395987853193920)]
private def V_h3r181 : PLift (RootOK F_h3r181 I_h3r181 = true) := ⟨by decide +kernel⟩
private def c_h3w388 : PLift ((go 2 F_h3r181 (pp F_h3r181) (ps F_h3r181) 235 0 I_h3r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n180 : Ext F_h3r181 235 0 2 :=
  (runD V_h3r181.down c_h3w388.down (by decide) (by decide))
private def c_h3w389 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 235 239 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r182 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (239, 1)]
private def I_h3r182 : List (ℕ × ℕ) := [(0, 1), (3, 3737113512), (3737113514, 3737113515), (3743847765, 3743847766), (3743847768, 7480961277), (7480961279, 7480961280)]
private def V_h3r182 : PLift (RootOK F_h3r182 I_h3r182 = true) := ⟨by decide +kernel⟩
private def c_h3w390 : PLift ((go 2 F_h3r182 (pp F_h3r182) (ps F_h3r182) 241 0 I_h3r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n181 : Ext F_h3r182 241 0 2 :=
  (runD V_h3r182.down c_h3w390.down (by decide) (by decide))
private def F_h3r183 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (239, 2)]
private def I_h3r183 : List (ℕ × ℕ) := [(0, 1), (3, 893201300754), (893201300756, 893201300757), (894779615835, 894779615836), (894779615838, 1787980916589), (1787980916591, 1787980916592)]
private def V_h3r183 : PLift (RootOK F_h3r183 I_h3r183 = true) := ⟨by decide +kernel⟩
private def c_h3w391 : PLift ((go 2 F_h3r183 (pp F_h3r183) (ps F_h3r183) 241 0 I_h3r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n182 : Ext F_h3r183 241 0 2 :=
  (runD V_h3r183.down c_h3w391.down (by decide) (by decide))
private def F_h3r184 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (239, 3)]
private def I_h3r184 : List (ℕ × ℕ) := [(0, 1), (3, 213475142051592), (213475142051594, 213475142051595), (213852328184565, 213852328184566), (213852328184568, 427327470236157), (427327470236159, 427327470236160)]
private def V_h3r184 : PLift (RootOK F_h3r184 I_h3r184 = true) := ⟨by decide +kernel⟩
private def c_h3w392 : PLift ((go 2 F_h3r184 (pp F_h3r184) (ps F_h3r184) 241 0 I_h3r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n183 : Ext F_h3r184 241 0 2 :=
  (runD V_h3r184.down c_h3w392.down (by decide) (by decide))
private def F_h3r185 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (241, 1)]
private def I_h3r185 : List (ℕ × ℕ) := [(0, 1), (3, 3768125586), (3768125588, 3768125589), (3775177035, 3775177036), (3775177038, 7543302621), (7543302623, 7543302624)]
private def V_h3r185 : PLift (RootOK F_h3r185 I_h3r185 = true) := ⟨by decide +kernel⟩
private def c_h3w393 : PLift ((go 2 F_h3r185 (pp F_h3r185) (ps F_h3r185) 243 0 I_h3r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n184 : Ext F_h3r185 243 0 2 :=
  (runD V_h3r185.down c_h3w393.down (by decide) (by decide))
private def F_h3r186 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (241, 2)]
private def I_h3r186 : List (ℕ × ℕ) := [(0, 1), (3, 908149437618), (908149437620, 908149437621), (909817665435, 909817665436), (909817665438, 1817967103053), (1817967103055, 1817967103056)]
private def V_h3r186 : PLift (RootOK F_h3r186 I_h3r186 = true) := ⟨by decide +kernel⟩
private def c_h3w394 : PLift ((go 2 F_h3r186 (pp F_h3r186) (ps F_h3r186) 243 0 I_h3r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n185 : Ext F_h3r186 243 0 2 :=
  (runD V_h3r186.down c_h3w394.down (by decide) (by decide))
private def F_h3r187 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (241, 3)]
private def I_h3r187 : List (ℕ × ℕ) := [(0, 1), (3, 218864045637330), (218864045637332, 218864045637333), (219266057369835, 219266057369836), (219266057369838, 438130103007165), (438130103007167, 438130103007168)]
private def V_h3r187 : PLift (RootOK F_h3r187 I_h3r187 = true) := ⟨by decide +kernel⟩
private def c_h3w395 : PLift ((go 2 F_h3r187 (pp F_h3r187) (ps F_h3r187) 243 0 I_h3r187 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n186 : Ext F_h3r187 243 0 2 :=
  (runD V_h3r187.down c_h3w395.down (by decide) (by decide))
private def c_h3w396 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 243 251 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r188 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (251, 1)]
private def I_h3r188 : List (ℕ × ℕ) := [(0, 1), (3, 3923185956), (3923185958, 3923185959), (3931823385, 3931823386), (3931823388, 7855009341), (7855009343, 7855009344)]
private def V_h3r188 : PLift (RootOK F_h3r188 I_h3r188 = true) := ⟨by decide +kernel⟩
private def c_h3w397 : PLift ((go 2 F_h3r188 (pp F_h3r188) (ps F_h3r188) 253 0 I_h3r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n187 : Ext F_h3r188 253 0 2 :=
  (runD V_h3r188.down c_h3w397.down (by decide) (by decide))
private def F_h3r189 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (251, 2)]
private def I_h3r189 : List (ℕ × ℕ) := [(0, 1), (3, 984750846378), (984750846380, 984750846381), (986887669635, 986887669636), (986887669638, 1971638516013), (1971638516015, 1971638516016)]
private def V_h3r189 : PLift (RootOK F_h3r189 I_h3r189 = true) := ⟨by decide +kernel⟩
private def c_h3w398 : PLift ((go 2 F_h3r189 (pp F_h3r189) (ps F_h3r189) 253 0 I_h3r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n188 : Ext F_h3r189 253 0 2 :=
  (runD V_h3r189.down c_h3w398.down (by decide) (by decide))
private def F_h3r190 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (251, 3)]
private def I_h3r190 : List (ℕ × ℕ) := [(0, 1), (3, 247172493612300), (247172493612302, 247172493612303), (247708805078385, 247708805078386), (247708805078388, 494881298690685), (494881298690687, 494881298690688)]
private def V_h3r190 : PLift (RootOK F_h3r190 I_h3r190 = true) := ⟨by decide +kernel⟩
private def c_h3w399 : PLift ((go 2 F_h3r190 (pp F_h3r190) (ps F_h3r190) 253 0 I_h3r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n189 : Ext F_h3r190 253 0 2 :=
  (runD V_h3r190.down c_h3w399.down (by decide) (by decide))
private def c_h3w400 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 253 257 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r191 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (257, 1)]
private def I_h3r191 : List (ℕ × ℕ) := [(0, 1), (3, 4016222178), (4016222180, 4016222181), (4025811195, 4025811196), (4025811198, 8042033373), (8042033375, 8042033376)]
private def V_h3r191 : PLift (RootOK F_h3r191 I_h3r191 = true) := ⟨by decide +kernel⟩
private def c_h3w401 : PLift ((go 2 F_h3r191 (pp F_h3r191) (ps F_h3r191) 259 0 I_h3r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n190 : Ext F_h3r191 259 0 2 :=
  (runD V_h3r191.down c_h3w401.down (by decide) (by decide))
private def F_h3r192 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (257, 2)]
private def I_h3r192 : List (ℕ × ℕ) := [(0, 1), (3, 1032200271186), (1032200271188, 1032200271189), (1034633477115, 1034633477116), (1034633477118, 2066833748301), (2066833748303, 2066833748304)]
private def V_h3r192 : PLift (RootOK F_h3r192 I_h3r192 = true) := ⟨by decide +kernel⟩
private def c_h3w402 : PLift ((go 2 F_h3r192 (pp F_h3r192) (ps F_h3r192) 259 0 I_h3r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n191 : Ext F_h3r192 259 0 2 :=
  (runD V_h3r192.down c_h3w402.down (by decide) (by decide))
private def F_h3r193 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (257, 3)]
private def I_h3r193 : List (ℕ × ℕ) := [(0, 1), (3, 265275500866242), (265275500866244, 265275500866245), (265900803618555, 265900803618556), (265900803618558, 531176304484797), (531176304484799, 531176304484800)]
private def V_h3r193 : PLift (RootOK F_h3r193 I_h3r193 = true) := ⟨by decide +kernel⟩
private def c_h3w403 : PLift ((go 2 F_h3r193 (pp F_h3r193) (ps F_h3r193) 259 0 I_h3r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n192 : Ext F_h3r193 259 0 2 :=
  (runD V_h3r193.down c_h3w403.down (by decide) (by decide))
private def c_h3w404 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 259 263 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r194 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (263, 1)]
private def I_h3r194 : List (ℕ × ℕ) := [(0, 1), (3, 4109258400), (4109258402, 4109258403), (4119799005, 4119799006), (4119799008, 8229057405), (8229057407, 8229057408)]
private def V_h3r194 : PLift (RootOK F_h3r194 I_h3r194 = true) := ⟨by decide +kernel⟩
private def c_h3w405 : PLift ((go 2 F_h3r194 (pp F_h3r194) (ps F_h3r194) 265 0 I_h3r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n193 : Ext F_h3r194 265 0 2 :=
  (runD V_h3r194.down c_h3w405.down (by decide) (by decide))
private def F_h3r195 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (263, 2)]
private def I_h3r195 : List (ℕ × ℕ) := [(0, 1), (3, 1080766130658), (1080766130660, 1080766130661), (1083507138315, 1083507138316), (1083507138318, 2164273268973), (2164273268975, 2164273268976)]
private def V_h3r195 : PLift (RootOK F_h3r195 I_h3r195 = true) := ⟨by decide +kernel⟩
private def c_h3w406 : PLift ((go 2 F_h3r195 (pp F_h3r195) (ps F_h3r195) 265 0 I_h3r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n194 : Ext F_h3r195 265 0 2 :=
  (runD V_h3r195.down c_h3w406.down (by decide) (by decide))
private def F_h3r196 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (263, 3)]
private def I_h3r196 : List (ℕ × ℕ) := [(0, 1), (3, 284241523534512), (284241523534514, 284241523534515), (284962377376845, 284962377376846), (284962377376848, 569203900911357), (569203900911359, 569203900911360)]
private def V_h3r196 : PLift (RootOK F_h3r196 I_h3r196 = true) := ⟨by decide +kernel⟩
private def c_h3w407 : PLift ((go 2 F_h3r196 (pp F_h3r196) (ps F_h3r196) 265 0 I_h3r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n195 : Ext F_h3r196 265 0 2 :=
  (runD V_h3r196.down c_h3w407.down (by decide) (by decide))
private def c_h3w408 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 265 269 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r197 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (269, 1)]
private def I_h3r197 : List (ℕ × ℕ) := [(0, 1), (3, 4202294622), (4202294624, 4202294625), (4213786815, 4213786816), (4213786818, 8416081437), (8416081439, 8416081440)]
private def V_h3r197 : PLift (RootOK F_h3r197 I_h3r197 = true) := ⟨by decide +kernel⟩
private def c_h3w409 : PLift ((go 2 F_h3r197 (pp F_h3r197) (ps F_h3r197) 271 0 I_h3r197 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n196 : Ext F_h3r197 271 0 2 :=
  (runD V_h3r197.down c_h3w409.down (by decide) (by decide))
private def F_h3r198 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (269, 2)]
private def I_h3r198 : List (ℕ × ℕ) := [(0, 1), (3, 1130448424794), (1130448424796, 1130448424797), (1133508653235, 1133508653236), (1133508653238, 2263957078029), (2263957078031, 2263957078032)]
private def V_h3r198 : PLift (RootOK F_h3r198 I_h3r198 = true) := ⟨by decide +kernel⟩
private def c_h3w410 : PLift ((go 2 F_h3r198 (pp F_h3r198) (ps F_h3r198) 271 0 I_h3r198 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n197 : Ext F_h3r198 271 0 2 :=
  (runD V_h3r198.down c_h3w410.down (by decide) (by decide))
private def F_h3r199 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (269, 3)]
private def I_h3r199 : List (ℕ × ℕ) := [(0, 1), (3, 304090657441062), (304090657441064, 304090657441065), (304913827720215, 304913827720216), (304913827720218, 609004485161277), (609004485161279, 609004485161280)]
private def V_h3r199 : PLift (RootOK F_h3r199 I_h3r199 = true) := ⟨by decide +kernel⟩
private def c_h3w411 : PLift ((go 2 F_h3r199 (pp F_h3r199) (ps F_h3r199) 271 0 I_h3r199 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n198 : Ext F_h3r199 271 0 2 :=
  (runD V_h3r199.down c_h3w411.down (by decide) (by decide))
private def F_h3r200 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (271, 1)]
private def I_h3r200 : List (ℕ × ℕ) := [(0, 1), (3, 4233306696), (4233306698, 4233306699), (4245116085, 4245116086), (4245116088, 8478422781), (8478422783, 8478422784)]
private def V_h3r200 : PLift (RootOK F_h3r200 I_h3r200 = true) := ⟨by decide +kernel⟩
private def c_h3w412 : PLift ((go 2 F_h3r200 (pp F_h3r200) (ps F_h3r200) 273 0 I_h3r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n199 : Ext F_h3r200 273 0 2 :=
  (runD V_h3r200.down c_h3w412.down (by decide) (by decide))
private def F_h3r201 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (271, 2)]
private def I_h3r201 : List (ℕ × ℕ) := [(0, 1), (3, 1147257286098), (1147257286100, 1147257286101), (1150426459035, 1150426459036), (1150426459038, 2297683745133), (2297683745135, 2297683745136)]
private def V_h3r201 : PLift (RootOK F_h3r201 I_h3r201 = true) := ⟨by decide +kernel⟩
private def c_h3w413 : PLift ((go 2 F_h3r201 (pp F_h3r201) (ps F_h3r201) 273 0 I_h3r201 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n200 : Ext F_h3r201 273 0 2 :=
  (runD V_h3r201.down c_h3w413.down (by decide) (by decide))
private def F_h3r202 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (271, 3)]
private def I_h3r202 : List (ℕ × ℕ) := [(0, 1), (3, 310906755704040), (310906755704042, 310906755704043), (311765570398485, 311765570398486), (311765570398488, 622672326102525), (622672326102527, 622672326102528)]
private def V_h3r202 : PLift (RootOK F_h3r202 I_h3r202 = true) := ⟨by decide +kernel⟩
private def c_h3w414 : PLift ((go 2 F_h3r202 (pp F_h3r202) (ps F_h3r202) 273 0 I_h3r202 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n201 : Ext F_h3r202 273 0 2 :=
  (runD V_h3r202.down c_h3w414.down (by decide) (by decide))
private def c_h3w415 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 273 277 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r203 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (277, 1)]
private def I_h3r203 : List (ℕ × ℕ) := [(0, 1), (3, 4326342918), (4326342920, 4326342921), (4339103895, 4339103896), (4339103898, 8665446813), (8665446815, 8665446816)]
private def V_h3r203 : PLift (RootOK F_h3r203 I_h3r203 = true) := ⟨by decide +kernel⟩
private def c_h3w416 : PLift ((go 2 F_h3r203 (pp F_h3r203) (ps F_h3r203) 279 0 I_h3r203 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n202 : Ext F_h3r203 279 0 2 :=
  (runD V_h3r203.down c_h3w416.down (by decide) (by decide))
private def F_h3r204 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (277, 2)]
private def I_h3r204 : List (ℕ × ℕ) := [(0, 1), (3, 1198428159786), (1198428159788, 1198428159789), (1201931778915, 1201931778916), (1201931778918, 2400359938701), (2400359938703, 2400359938704)]
private def V_h3r204 : PLift (RootOK F_h3r204 I_h3r204 = true) := ⟨by decide +kernel⟩
private def c_h3w417 : PLift ((go 2 F_h3r204 (pp F_h3r204) (ps F_h3r204) 279 0 I_h3r204 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n203 : Ext F_h3r204 279 0 2 :=
  (runD V_h3r204.down c_h3w417.down (by decide) (by decide))
private def F_h3r205 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (277, 3)]
private def I_h3r205 : List (ℕ × ℕ) := [(0, 1), (3, 331964631432222), (331964631432224, 331964631432225), (332935102759455, 332935102759456), (332935102759458, 664899734191677), (664899734191679, 664899734191680)]
private def V_h3r205 : PLift (RootOK F_h3r205 I_h3r205 = true) := ⟨by decide +kernel⟩
private def c_h3w418 : PLift ((go 2 F_h3r205 (pp F_h3r205) (ps F_h3r205) 279 0 I_h3r205 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n204 : Ext F_h3r205 279 0 2 :=
  (runD V_h3r205.down c_h3w418.down (by decide) (by decide))
private def c_h3w419 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 279 281 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r206 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (281, 1)]
private def I_h3r206 : List (ℕ × ℕ) := [(0, 1), (3, 4388367066), (4388367068, 4388367069), (4401762435, 4401762436), (4401762438, 8790129501), (8790129503, 8790129504)]
private def V_h3r206 : PLift (RootOK F_h3r206 I_h3r206 = true) := ⟨by decide +kernel⟩
private def c_h3w420 : PLift ((go 2 F_h3r206 (pp F_h3r206) (ps F_h3r206) 283 0 I_h3r206 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n205 : Ext F_h3r206 283 0 2 :=
  (runD V_h3r206.down c_h3w420.down (by decide) (by decide))
private def F_h3r207 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (281, 2)]
private def I_h3r207 : List (ℕ × ℕ) := [(0, 1), (3, 1233162317058), (1233162317060, 1233162317061), (1236895244235, 1236895244236), (1236895244238, 2470057561293), (2470057561295, 2470057561296)]
private def V_h3r207 : PLift (RootOK F_h3r207 I_h3r207 = true) := ⟨by decide +kernel⟩
private def c_h3w421 : PLift ((go 2 F_h3r207 (pp F_h3r207) (ps F_h3r207) 283 0 I_h3r207 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n206 : Ext F_h3r207 283 0 2 :=
  (runD V_h3r207.down c_h3w421.down (by decide) (by decide))
private def F_h3r208 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (281, 3)]
private def I_h3r208 : List (ℕ × ℕ) := [(0, 1), (3, 346518642264810), (346518642264812, 346518642264813), (347567563630035, 347567563630036), (347567563630038, 694086205894845), (694086205894847, 694086205894848)]
private def V_h3r208 : PLift (RootOK F_h3r208 I_h3r208 = true) := ⟨by decide +kernel⟩
private def c_h3w422 : PLift ((go 2 F_h3r208 (pp F_h3r208) (ps F_h3r208) 283 0 I_h3r208 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n207 : Ext F_h3r208 283 0 2 :=
  (runD V_h3r208.down c_h3w422.down (by decide) (by decide))
private def F_h3r209 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (283, 1)]
private def I_h3r209 : List (ℕ × ℕ) := [(0, 1), (3, 4419379140), (4419379142, 4419379143), (4433091705, 4433091706), (4433091708, 8852470845), (8852470847, 8852470848)]
private def V_h3r209 : PLift (RootOK F_h3r209 I_h3r209 = true) := ⟨by decide +kernel⟩
private def c_h3w423 : PLift ((go 2 F_h3r209 (pp F_h3r209) (ps F_h3r209) 285 0 I_h3r209 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n208 : Ext F_h3r209 285 0 2 :=
  (runD V_h3r209.down c_h3w423.down (by decide) (by decide))
private def F_h3r210 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (283, 2)]
private def I_h3r210 : List (ℕ × ℕ) := [(0, 1), (3, 1250715468138), (1250715468140, 1250715468141), (1254564952515, 1254564952516), (1254564952518, 2505280420653), (2505280420655, 2505280420656)]
private def V_h3r210 : PLift (RootOK F_h3r210 I_h3r210 = true) := ⟨by decide +kernel⟩
private def c_h3w424 : PLift ((go 2 F_h3r210 (pp F_h3r210) (ps F_h3r210) 285 0 I_h3r210 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n209 : Ext F_h3r210 285 0 2 :=
  (runD V_h3r210.down c_h3w424.down (by decide) (by decide))
private def F_h3r211 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (283, 3)]
private def I_h3r211 : List (ℕ × ℕ) := [(0, 1), (3, 353952508654572), (353952508654574, 353952508654575), (355041881561745, 355041881561746), (355041881561748, 708994390216317), (708994390216319, 708994390216320)]
private def V_h3r211 : PLift (RootOK F_h3r211 I_h3r211 = true) := ⟨by decide +kernel⟩
private def c_h3w425 : PLift ((go 2 F_h3r211 (pp F_h3r211) (ps F_h3r211) 285 0 I_h3r211 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n210 : Ext F_h3r211 285 0 2 :=
  (runD V_h3r211.down c_h3w425.down (by decide) (by decide))
private def c_h3w426 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 285 293 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r212 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (293, 1)]
private def I_h3r212 : List (ℕ × ℕ) := [(0, 1), (3, 4574439510), (4574439512, 4574439513), (4589738055, 4589738056), (4589738058, 9164177565), (9164177567, 9164177568)]
private def V_h3r212 : PLift (RootOK F_h3r212 I_h3r212 = true) := ⟨by decide +kernel⟩
private def c_h3w427 : PLift ((go 2 F_h3r212 (pp F_h3r212) (ps F_h3r212) 295 0 I_h3r212 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n211 : Ext F_h3r212 295 0 2 :=
  (runD V_h3r212.down c_h3w427.down (by decide) (by decide))
private def F_h3r213 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (293, 2)]
private def I_h3r213 : List (ℕ × ℕ) := [(0, 1), (3, 1340341947978), (1340341947980, 1340341947981), (1344793250115, 1344793250116), (1344793250118, 2685135198093), (2685135198095, 2685135198096)]
private def V_h3r213 : PLift (RootOK F_h3r213 I_h3r213 = true) := ⟨by decide +kernel⟩
private def c_h3w428 : PLift ((go 2 F_h3r213 (pp F_h3r213) (ps F_h3r213) 295 0 I_h3r213 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n212 : Ext F_h3r213 295 0 2 :=
  (runD V_h3r213.down c_h3w428.down (by decide) (by decide))
private def F_h3r214 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (293, 3)]
private def I_h3r214 : List (ℕ × ℕ) := [(0, 1), (3, 392720221929102), (392720221929104, 392720221929105), (394024422283695, 394024422283696), (394024422283698, 786744644212797), (786744644212799, 786744644212800)]
private def V_h3r214 : PLift (RootOK F_h3r214 I_h3r214 = true) := ⟨by decide +kernel⟩
private def c_h3w429 : PLift ((go 2 F_h3r214 (pp F_h3r214) (ps F_h3r214) 295 0 I_h3r214 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n213 : Ext F_h3r214 295 0 2 :=
  (runD V_h3r214.down c_h3w429.down (by decide) (by decide))
private def c_h3w430 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 295 307 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def F_h3r215 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (307, 1)]
private def I_h3r215 : List (ℕ × ℕ) := [(0, 1), (3, 4791524028), (4791524030, 4791524031), (4809042945, 4809042946), (4809042948, 9600566973), (9600566975, 9600566976)]
private def V_h3r215 : PLift (RootOK F_h3r215 I_h3r215 = true) := ⟨by decide +kernel⟩
private def c_h3w431 : PLift ((go 2 F_h3r215 (pp F_h3r215) (ps F_h3r215) 309 0 I_h3r215 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n214 : Ext F_h3r215 309 0 2 :=
  (runD V_h3r215.down c_h3w431.down (by decide) (by decide))
private def F_h3r216 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (307, 2)]
private def I_h3r216 : List (ℕ × ℕ) := [(0, 1), (3, 1471029048186), (1471029048188, 1471029048189), (1476376184115, 1476376184116), (1476376184118, 2947405232301), (2947405232303, 2947405232304)]
private def V_h3r216 : PLift (RootOK F_h3r216 I_h3r216 = true) := ⟨by decide +kernel⟩
private def c_h3w432 : PLift ((go 2 F_h3r216 (pp F_h3r216) (ps F_h3r216) 309 0 I_h3r216 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n215 : Ext F_h3r216 309 0 2 :=
  (runD V_h3r216.down c_h3w432.down (by decide) (by decide))
private def F_h3r217 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 2), (307, 3)]
private def I_h3r217 : List (ℕ × ℕ) := [(0, 1), (3, 451605948964692), (451605948964694, 451605948964695), (453247488523305, 453247488523306), (453247488523308, 904853437487997), (904853437487999, 904853437488000)]
private def V_h3r217 : PLift (RootOK F_h3r217 I_h3r217 = true) := ⟨by decide +kernel⟩
private def c_h3w433 : PLift ((go 2 F_h3r217 (pp F_h3r217) (ps F_h3r217) 309 0 I_h3r217 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n216 : Ext F_h3r217 309 0 2 :=
  (runD V_h3r217.down c_h3w433.down (by decide) (by decide))
private def c_h3w434 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 309 313 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w435 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 313 317 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w436 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 317 331 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w437 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 331 337 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w438 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 337 347 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w439 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 347 349 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w440 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 349 353 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w441 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 353 359 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w442 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 359 367 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w443 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 367 373 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w444 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 373 379 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w445 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 379 383 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w446 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 383 389 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w447 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 389 397 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w448 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 397 401 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w449 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 401 409 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w450 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 409 419 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w451 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 419 421 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w452 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 421 431 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w453 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 431 433 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w454 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 433 439 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w455 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 439 443 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w456 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 443 449 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w457 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 449 457 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w458 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 457 463 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w459 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 463 479 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w460 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 479 491 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w461 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 491 509 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w462 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 509 547 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w463 : PLift ((go 3 F_h3r172 (pp F_h3r172) (ps F_h3r172) 547 0 I_h3r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n217 : Ext F_h3r172 225 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_h3r172.down c_h3w378.down (by decide) (by decide)) (ext_split (ext_peel (p := 227) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n172, h3n173, h3n174]) (by decide)) (ext_peel (p := 229) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n175, h3n176, h3n177]) (by decide)))) (ext_split (ext_split (runD V_h3r172.down c_h3w385.down (by decide) (by decide)) (ext_peel (p := 233) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n178, h3n179, h3n180]) (by decide))) (ext_split (runD V_h3r172.down c_h3w389.down (by decide) (by decide)) (ext_peel (p := 239) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n181, h3n182, h3n183]) (by decide))))) (ext_split (ext_split (ext_peel (p := 241) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n184, h3n185, h3n186]) (by decide)) (ext_split (runD V_h3r172.down c_h3w396.down (by decide) (by decide)) (ext_peel (p := 251) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n187, h3n188, h3n189]) (by decide)))) (ext_split (ext_split (runD V_h3r172.down c_h3w400.down (by decide) (by decide)) (ext_peel (p := 257) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n190, h3n191, h3n192]) (by decide))) (ext_split (runD V_h3r172.down c_h3w404.down (by decide) (by decide)) (ext_peel (p := 263) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n193, h3n194, h3n195]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_h3r172.down c_h3w408.down (by decide) (by decide)) (ext_split (ext_peel (p := 269) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n196, h3n197, h3n198]) (by decide)) (ext_peel (p := 271) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n199, h3n200, h3n201]) (by decide)))) (ext_split (ext_split (runD V_h3r172.down c_h3w415.down (by decide) (by decide)) (ext_peel (p := 277) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n202, h3n203, h3n204]) (by decide))) (ext_split (runD V_h3r172.down c_h3w419.down (by decide) (by decide)) (ext_peel (p := 281) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n205, h3n206, h3n207]) (by decide))))) (ext_split (ext_split (ext_peel (p := 283) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n208, h3n209, h3n210]) (by decide)) (ext_split (runD V_h3r172.down c_h3w426.down (by decide) (by decide)) (ext_peel (p := 293) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n211, h3n212, h3n213]) (by decide)))) (ext_split (ext_split (runD V_h3r172.down c_h3w430.down (by decide) (by decide)) (ext_peel (p := 307) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [h3n214, h3n215, h3n216]) (by decide))) (ext_split (runD V_h3r172.down c_h3w434.down (by decide) (by decide)) (runD V_h3r172.down c_h3w435.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_h3r172.down c_h3w436.down (by decide) (by decide)) (ext_split (runD V_h3r172.down c_h3w437.down (by decide) (by decide)) (runD V_h3r172.down c_h3w438.down (by decide) (by decide)))) (ext_split (ext_split (runD V_h3r172.down c_h3w439.down (by decide) (by decide)) (runD V_h3r172.down c_h3w440.down (by decide) (by decide))) (ext_split (runD V_h3r172.down c_h3w441.down (by decide) (by decide)) (runD V_h3r172.down c_h3w442.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r172.down c_h3w443.down (by decide) (by decide)) (ext_split (runD V_h3r172.down c_h3w444.down (by decide) (by decide)) (runD V_h3r172.down c_h3w445.down (by decide) (by decide)))) (ext_split (ext_split (runD V_h3r172.down c_h3w446.down (by decide) (by decide)) (runD V_h3r172.down c_h3w447.down (by decide) (by decide))) (ext_split (runD V_h3r172.down c_h3w448.down (by decide) (by decide)) (runD V_h3r172.down c_h3w449.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_h3r172.down c_h3w450.down (by decide) (by decide)) (ext_split (runD V_h3r172.down c_h3w451.down (by decide) (by decide)) (runD V_h3r172.down c_h3w452.down (by decide) (by decide)))) (ext_split (ext_split (runD V_h3r172.down c_h3w453.down (by decide) (by decide)) (runD V_h3r172.down c_h3w454.down (by decide) (by decide))) (ext_split (runD V_h3r172.down c_h3w455.down (by decide) (by decide)) (runD V_h3r172.down c_h3w456.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r172.down c_h3w457.down (by decide) (by decide)) (ext_split (runD V_h3r172.down c_h3w458.down (by decide) (by decide)) (runD V_h3r172.down c_h3w459.down (by decide) (by decide)))) (ext_split (ext_split (runD V_h3r172.down c_h3w460.down (by decide) (by decide)) (runD V_h3r172.down c_h3w461.down (by decide) (by decide))) (ext_split (runD V_h3r172.down c_h3w462.down (by decide) (by decide)) (runD V_h3r172.down c_h3w463.down (by decide) (by decide))))))))
private def F_h3r218 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 3)]
private def I_h3r218 : List (ℕ × ℕ) := [(0, 1), (3, 3457846872), (3457846874, 3457846875), (3493213605, 3493213606), (3493213608, 6951060477), (6951060479, 6951060480)]
private def V_h3r218 : PLift (RootOK F_h3r218 I_h3r218 = true) := ⟨by decide +kernel⟩
private def c_h3w464 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 225 229 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w465 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 229 233 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w466 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 233 239 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w467 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 239 241 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w468 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 241 251 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w469 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 251 257 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w470 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 257 263 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w471 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 263 269 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w472 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 269 271 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w473 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 271 277 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w474 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 277 281 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w475 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 281 283 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w476 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 283 293 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w477 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 293 307 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w478 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 307 311 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w479 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 311 313 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w480 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 313 317 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w481 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 317 331 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w482 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 331 337 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w483 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 337 347 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w484 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 347 349 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w485 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 349 353 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w486 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 353 359 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w487 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 359 373 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w488 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 373 383 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w489 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 383 397 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w490 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 397 409 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w491 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 409 421 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w492 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 421 433 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w493 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 433 449 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w494 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 449 463 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w495 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 463 491 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w496 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 491 541 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w497 : PLift ((go 3 F_h3r218 (pp F_h3r218) (ps F_h3r218) 541 0 I_h3r218 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n218 : Ext F_h3r218 225 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_h3r218.down c_h3w464.down (by decide) (by decide)) (runD V_h3r218.down c_h3w465.down (by decide) (by decide))) (ext_split (runD V_h3r218.down c_h3w466.down (by decide) (by decide)) (runD V_h3r218.down c_h3w467.down (by decide) (by decide)))) (ext_split (ext_split (runD V_h3r218.down c_h3w468.down (by decide) (by decide)) (runD V_h3r218.down c_h3w469.down (by decide) (by decide))) (ext_split (runD V_h3r218.down c_h3w470.down (by decide) (by decide)) (runD V_h3r218.down c_h3w471.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_h3r218.down c_h3w472.down (by decide) (by decide)) (runD V_h3r218.down c_h3w473.down (by decide) (by decide))) (ext_split (runD V_h3r218.down c_h3w474.down (by decide) (by decide)) (runD V_h3r218.down c_h3w475.down (by decide) (by decide)))) (ext_split (ext_split (runD V_h3r218.down c_h3w476.down (by decide) (by decide)) (runD V_h3r218.down c_h3w477.down (by decide) (by decide))) (ext_split (runD V_h3r218.down c_h3w478.down (by decide) (by decide)) (ext_split (runD V_h3r218.down c_h3w479.down (by decide) (by decide)) (runD V_h3r218.down c_h3w480.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_h3r218.down c_h3w481.down (by decide) (by decide)) (runD V_h3r218.down c_h3w482.down (by decide) (by decide))) (ext_split (runD V_h3r218.down c_h3w483.down (by decide) (by decide)) (runD V_h3r218.down c_h3w484.down (by decide) (by decide)))) (ext_split (ext_split (runD V_h3r218.down c_h3w485.down (by decide) (by decide)) (runD V_h3r218.down c_h3w486.down (by decide) (by decide))) (ext_split (runD V_h3r218.down c_h3w487.down (by decide) (by decide)) (runD V_h3r218.down c_h3w488.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_h3r218.down c_h3w489.down (by decide) (by decide)) (runD V_h3r218.down c_h3w490.down (by decide) (by decide))) (ext_split (runD V_h3r218.down c_h3w491.down (by decide) (by decide)) (runD V_h3r218.down c_h3w492.down (by decide) (by decide)))) (ext_split (ext_split (runD V_h3r218.down c_h3w493.down (by decide) (by decide)) (runD V_h3r218.down c_h3w494.down (by decide) (by decide))) (ext_split (runD V_h3r218.down c_h3w495.down (by decide) (by decide)) (ext_split (runD V_h3r218.down c_h3w496.down (by decide) (by decide)) (runD V_h3r218.down c_h3w497.down (by decide) (by decide))))))))
private def F_h3r219 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (223, 4)]
private def I_h3r219 : List (ℕ × ℕ) := [(0, 1), (3, 771099853746), (771099853748, 771099853749), (778986633915, 778986633916), (778986633918, 1550086487661), (1550086487663, 1550086487664)]
private def V_h3r219 : PLift (RootOK F_h3r219 I_h3r219 = true) := ⟨by decide +kernel⟩
private def c_h3w498 : PLift ((go 3 F_h3r219 (pp F_h3r219) (ps F_h3r219) 225 239 I_h3r219 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w499 : PLift ((go 3 F_h3r219 (pp F_h3r219) (ps F_h3r219) 239 251 I_h3r219 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w500 : PLift ((go 3 F_h3r219 (pp F_h3r219) (ps F_h3r219) 251 269 I_h3r219 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w501 : PLift ((go 3 F_h3r219 (pp F_h3r219) (ps F_h3r219) 269 283 I_h3r219 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w502 : PLift ((go 3 F_h3r219 (pp F_h3r219) (ps F_h3r219) 283 313 I_h3r219 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w503 : PLift ((go 3 F_h3r219 (pp F_h3r219) (ps F_h3r219) 313 349 I_h3r219 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w504 : PLift ((go 3 F_h3r219 (pp F_h3r219) (ps F_h3r219) 349 383 I_h3r219 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w505 : PLift ((go 3 F_h3r219 (pp F_h3r219) (ps F_h3r219) 383 431 I_h3r219 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w506 : PLift ((go 3 F_h3r219 (pp F_h3r219) (ps F_h3r219) 431 487 I_h3r219 []).isSome = true) := ⟨by decide +kernel⟩
private def c_h3w507 : PLift ((go 3 F_h3r219 (pp F_h3r219) (ps F_h3r219) 487 0 I_h3r219 []).isSome = true) := ⟨by decide +kernel⟩
private lemma h3n219 : Ext F_h3r219 225 0 3 :=
  (ext_split (ext_split (ext_split (runD V_h3r219.down c_h3w498.down (by decide) (by decide)) (runD V_h3r219.down c_h3w499.down (by decide) (by decide))) (ext_split (runD V_h3r219.down c_h3w500.down (by decide) (by decide)) (ext_split (runD V_h3r219.down c_h3w501.down (by decide) (by decide)) (runD V_h3r219.down c_h3w502.down (by decide) (by decide))))) (ext_split (ext_split (runD V_h3r219.down c_h3w503.down (by decide) (by decide)) (runD V_h3r219.down c_h3w504.down (by decide) (by decide))) (ext_split (runD V_h3r219.down c_h3w505.down (by decide) (by decide)) (ext_split (runD V_h3r219.down c_h3w506.down (by decide) (by decide)) (runD V_h3r219.down c_h3w507.down (by decide) (by decide))))))
private lemma k_4 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (223, 2, false)] 225 0 3 (10 ^ 21) :=
  linkI (p := 223) (a := 2) (ex := false) (fun e hae _ => ext_from (E := 4) (by norm_num) (by decide) (fun e h1 h2 => by interval_cases e; exacts [h3n217, h3n218, h3n219]) e hae)

end Erdos470S173H3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1.H3]
  exact ⟨Erdos470S173H3.k_0, Erdos470S173H3.k_1, Erdos470S173H3.k_2, Erdos470S173H3.k_3, Erdos470S173H3.k_4⟩
