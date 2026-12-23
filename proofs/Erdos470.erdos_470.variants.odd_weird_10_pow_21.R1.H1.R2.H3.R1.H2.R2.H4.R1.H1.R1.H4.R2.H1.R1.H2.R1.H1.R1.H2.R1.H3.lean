import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H2.R1.H3: odd weird numbers below 10^21 with prefix 3^2*5*7 and first new prime and exponent as listed in the statement. A kernel-checked exhaustive search over the remaining primes with abundance and size caps, ending at every abundant end in a pseudoperfect witness or a non-deficient proper divisor; the last prime is handled through subset-sum interval lists; the search is cut into small PLift checks joined by window-split and peel lemmas. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of `bdolan02` (PRs 235310, 235023). -/
namespace Erdos470S173Ln08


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

private def F_n08r0 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2)]
private def I_n08r0 : List (ℕ × ℕ) := [(0, 1), (3, 11392434), (11392436, 11392437), (11491515, 11491516), (11491518, 22883949), (22883951, 22883952)]
private def V_n08r0 : PLift (RootOK F_n08r0 I_n08r0 = true) := ⟨by decide +kernel⟩
private def c_n08w0 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 193 233 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r1 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (233, 1)]
private def I_n08r1 : List (ℕ × ℕ) := [(0, 1), (3, 2677321770), (2677321772, 2677321773), (2677522995, 2677522996), (2677522998, 5354844765), (5354844767, 5354844768)]
private def V_n08r1 : PLift (RootOK F_n08r1 I_n08r1 = true) := ⟨by decide +kernel⟩
private def c_n08w1 : PLift ((go 2 F_n08r1 (pp F_n08r1) (ps F_n08r1) 235 28577 I_n08r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w2 : PLift ((go 2 F_n08r1 (pp F_n08r1) (ps F_n08r1) 28577 30557 I_n08r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w3 : PLift ((go 2 F_n08r1 (pp F_n08r1) (ps F_n08r1) 30557 32531 I_n08r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w4 : PLift ((go 2 F_n08r1 (pp F_n08r1) (ps F_n08r1) 32531 34485 I_n08r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w5 : PLift ((go 2 F_n08r1 (pp F_n08r1) (ps F_n08r1) 34485 36473 I_n08r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w6 : PLift ((go 2 F_n08r1 (pp F_n08r1) (ps F_n08r1) 36473 38419 I_n08r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w7 : PLift ((go 2 F_n08r1 (pp F_n08r1) (ps F_n08r1) 38419 40409 I_n08r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w8 : PLift ((go 2 F_n08r1 (pp F_n08r1) (ps F_n08r1) 40409 42331 I_n08r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w9 : PLift ((go 2 F_n08r1 (pp F_n08r1) (ps F_n08r1) 42331 44315 I_n08r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w10 : PLift ((go 2 F_n08r1 (pp F_n08r1) (ps F_n08r1) 44315 46335 I_n08r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w11 : PLift ((go 2 F_n08r1 (pp F_n08r1) (ps F_n08r1) 46335 48341 I_n08r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w12 : PLift ((go 2 F_n08r1 (pp F_n08r1) (ps F_n08r1) 48341 50305 I_n08r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w13 : PLift ((go 2 F_n08r1 (pp F_n08r1) (ps F_n08r1) 50305 52299 I_n08r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w14 : PLift ((go 2 F_n08r1 (pp F_n08r1) (ps F_n08r1) 52299 0 I_n08r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n0 : Ext F_n08r1 235 0 2 :=
  (ext_split (ext_split (ext_split (runD V_n08r1.down c_n08w1.down (by decide) (by decide)) (ext_split (runD V_n08r1.down c_n08w2.down (by decide) (by decide)) (runD V_n08r1.down c_n08w3.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n08r1.down c_n08w4.down (by decide) (by decide)) (runD V_n08r1.down c_n08w5.down (by decide) (by decide))) (ext_split (runD V_n08r1.down c_n08w6.down (by decide) (by decide)) (runD V_n08r1.down c_n08w7.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n08r1.down c_n08w8.down (by decide) (by decide)) (ext_split (runD V_n08r1.down c_n08w9.down (by decide) (by decide)) (runD V_n08r1.down c_n08w10.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n08r1.down c_n08w11.down (by decide) (by decide)) (runD V_n08r1.down c_n08w12.down (by decide) (by decide))) (ext_split (runD V_n08r1.down c_n08w13.down (by decide) (by decide)) (runD V_n08r1.down c_n08w14.down (by decide) (by decide))))))

private def F_n08r2 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (233, 2)]
private def I_n08r2 : List (ℕ × ℕ) := [(0, 1), (3, 623838857058), (623838857060, 623838857061), (623862857835, 623862857836), (623862857838, 1247701714893), (1247701714895, 1247701714896)]
private def V_n08r2 : PLift (RootOK F_n08r2 I_n08r2 = true) := ⟨by decide +kernel⟩
private def c_n08w15 : PLift ((go 2 F_n08r2 (pp F_n08r2) (ps F_n08r2) 235 0 I_n08r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n1 : Ext F_n08r2 235 0 2 :=
  (runD V_n08r2.down c_n08w15.down (by decide) (by decide))

private def F_n08r3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (233, 3)]
private def I_n08r3 : List (ℕ × ℕ) := [(0, 1), (3, 145354476579162), (145354476579164, 145354476579165), (145360045875555, 145360045875556), (145360045875558, 290714522454717), (290714522454719, 290714522454720)]
private def V_n08r3 : PLift (RootOK F_n08r3 I_n08r3 = true) := ⟨by decide +kernel⟩
private def c_n08w16 : PLift ((go 2 F_n08r3 (pp F_n08r3) (ps F_n08r3) 235 0 I_n08r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n2 : Ext F_n08r3 235 0 2 :=
  (runD V_n08r3.down c_n08w16.down (by decide) (by decide))

private def c_n08w17 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 235 239 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (239, 1)]
private def I_n08r4 : List (ℕ × ℕ) := [(0, 1), (3, 2745676392), (2745676394, 2745676395), (2746472085, 2746472086), (2746472088, 5492148477), (5492148479, 5492148480)]
private def V_n08r4 : PLift (RootOK F_n08r4 I_n08r4 = true) := ⟨by decide +kernel⟩
private def c_n08w18 : PLift ((go 2 F_n08r4 (pp F_n08r4) (ps F_n08r4) 241 8699 I_n08r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w19 : PLift ((go 2 F_n08r4 (pp F_n08r4) (ps F_n08r4) 8699 10593 I_n08r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w20 : PLift ((go 2 F_n08r4 (pp F_n08r4) (ps F_n08r4) 10593 12491 I_n08r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w21 : PLift ((go 2 F_n08r4 (pp F_n08r4) (ps F_n08r4) 12491 0 I_n08r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n3 : Ext F_n08r4 241 0 2 :=
  (ext_split (ext_split (runD V_n08r4.down c_n08w18.down (by decide) (by decide)) (runD V_n08r4.down c_n08w19.down (by decide) (by decide))) (ext_split (runD V_n08r4.down c_n08w20.down (by decide) (by decide)) (runD V_n08r4.down c_n08w21.down (by decide) (by decide))))

private def F_n08r5 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (239, 2)]
private def I_n08r5 : List (ℕ × ℕ) := [(0, 1), (3, 656239542354), (656239542356, 656239542357), (656406828315, 656406828316), (656406828318, 1312646370669), (1312646370671, 1312646370672)]
private def V_n08r5 : PLift (RootOK F_n08r5 I_n08r5 = true) := ⟨by decide +kernel⟩
private def c_n08w22 : PLift ((go 2 F_n08r5 (pp F_n08r5) (ps F_n08r5) 241 9733 I_n08r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w23 : PLift ((go 2 F_n08r5 (pp F_n08r5) (ps F_n08r5) 9733 11633 I_n08r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w24 : PLift ((go 2 F_n08r5 (pp F_n08r5) (ps F_n08r5) 11633 13531 I_n08r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w25 : PLift ((go 2 F_n08r5 (pp F_n08r5) (ps F_n08r5) 13531 15427 I_n08r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w26 : PLift ((go 2 F_n08r5 (pp F_n08r5) (ps F_n08r5) 15427 0 I_n08r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n4 : Ext F_n08r5 241 0 2 :=
  (ext_split (ext_split (runD V_n08r5.down c_n08w22.down (by decide) (by decide)) (runD V_n08r5.down c_n08w23.down (by decide) (by decide))) (ext_split (runD V_n08r5.down c_n08w24.down (by decide) (by decide)) (ext_split (runD V_n08r5.down c_n08w25.down (by decide) (by decide)) (runD V_n08r5.down c_n08w26.down (by decide) (by decide)))))

private def F_n08r6 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (239, 3)]
private def I_n08r6 : List (ℕ × ℕ) := [(0, 1), (3, 156841273507272), (156841273507274, 156841273507275), (156881231967285, 156881231967286), (156881231967288, 313722505474557), (313722505474559, 313722505474560)]
private def V_n08r6 : PLift (RootOK F_n08r6 I_n08r6 = true) := ⟨by decide +kernel⟩
private def c_n08w27 : PLift ((go 2 F_n08r6 (pp F_n08r6) (ps F_n08r6) 241 0 I_n08r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n5 : Ext F_n08r6 241 0 2 :=
  (runD V_n08r6.down c_n08w27.down (by decide) (by decide))

private def F_n08r7 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (241, 1)]
private def I_n08r7 : List (ℕ × ℕ) := [(0, 1), (3, 2768461266), (2768461268, 2768461269), (2769455115, 2769455116), (2769455118, 5537916381), (5537916383, 5537916384)]
private def V_n08r7 : PLift (RootOK F_n08r7 I_n08r7 = true) := ⟨by decide +kernel⟩
private def c_n08w28 : PLift ((go 2 F_n08r7 (pp F_n08r7) (ps F_n08r7) 243 7097 I_n08r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w29 : PLift ((go 2 F_n08r7 (pp F_n08r7) (ps F_n08r7) 7097 8967 I_n08r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w30 : PLift ((go 2 F_n08r7 (pp F_n08r7) (ps F_n08r7) 8967 10847 I_n08r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w31 : PLift ((go 2 F_n08r7 (pp F_n08r7) (ps F_n08r7) 10847 0 I_n08r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n6 : Ext F_n08r7 243 0 2 :=
  (ext_split (ext_split (runD V_n08r7.down c_n08w28.down (by decide) (by decide)) (runD V_n08r7.down c_n08w29.down (by decide) (by decide))) (ext_split (runD V_n08r7.down c_n08w30.down (by decide) (by decide)) (runD V_n08r7.down c_n08w31.down (by decide) (by decide))))

private def F_n08r8 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (241, 2)]
private def I_n08r8 : List (ℕ × ℕ) := [(0, 1), (3, 667222049778), (667222049780, 667222049781), (667438682715, 667438682716), (667438682718, 1334660732493), (1334660732495, 1334660732496)]
private def V_n08r8 : PLift (RootOK F_n08r8 I_n08r8 = true) := ⟨by decide +kernel⟩
private def c_n08w32 : PLift ((go 2 F_n08r8 (pp F_n08r8) (ps F_n08r8) 243 8047 I_n08r8 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w33 : PLift ((go 2 F_n08r8 (pp F_n08r8) (ps F_n08r8) 8047 9915 I_n08r8 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w34 : PLift ((go 2 F_n08r8 (pp F_n08r8) (ps F_n08r8) 9915 11823 I_n08r8 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w35 : PLift ((go 2 F_n08r8 (pp F_n08r8) (ps F_n08r8) 11823 0 I_n08r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n7 : Ext F_n08r8 243 0 2 :=
  (ext_split (ext_split (runD V_n08r8.down c_n08w32.down (by decide) (by decide)) (runD V_n08r8.down c_n08w33.down (by decide) (by decide))) (ext_split (runD V_n08r8.down c_n08w34.down (by decide) (by decide)) (runD V_n08r8.down c_n08w35.down (by decide) (by decide))))

private def F_n08r9 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (241, 3)]
private def I_n08r9 : List (ℕ × ℕ) := [(0, 1), (3, 160800536881170), (160800536881172, 160800536881173), (160852722534315, 160852722534316), (160852722534318, 321653259415485), (321653259415487, 321653259415488)]
private def V_n08r9 : PLift (RootOK F_n08r9 I_n08r9 = true) := ⟨by decide +kernel⟩
private def c_n08w36 : PLift ((go 2 F_n08r9 (pp F_n08r9) (ps F_n08r9) 243 0 I_n08r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n8 : Ext F_n08r9 243 0 2 :=
  (runD V_n08r9.down c_n08w36.down (by decide) (by decide))

private def c_n08w37 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 243 251 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r10 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (251, 1)]
private def I_n08r10 : List (ℕ × ℕ) := [(0, 1), (3, 2882385636), (2882385638, 2882385639), (2884370265, 2884370266), (2884370268, 5766755901), (5766755903, 5766755904)]
private def V_n08r10 : PLift (RootOK F_n08r10 I_n08r10 = true) := ⟨by decide +kernel⟩
private def c_n08w38 : PLift ((go 2 F_n08r10 (pp F_n08r10) (ps F_n08r10) 253 4275 I_n08r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w39 : PLift ((go 2 F_n08r10 (pp F_n08r10) (ps F_n08r10) 4275 5683 I_n08r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w40 : PLift ((go 2 F_n08r10 (pp F_n08r10) (ps F_n08r10) 5683 0 I_n08r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n9 : Ext F_n08r10 253 0 2 :=
  (ext_split (runD V_n08r10.down c_n08w38.down (by decide) (by decide)) (ext_split (runD V_n08r10.down c_n08w39.down (by decide) (by decide)) (runD V_n08r10.down c_n08w40.down (by decide) (by decide))))

private def F_n08r11 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (251, 2)]
private def I_n08r11 : List (ℕ × ℕ) := [(0, 1), (3, 723501679338), (723501679340, 723501679341), (723976936515, 723976936516), (723976936518, 1447478615853), (1447478615855, 1447478615856)]
private def V_n08r11 : PLift (RootOK F_n08r11 I_n08r11 = true) := ⟨by decide +kernel⟩
private def c_n08w41 : PLift ((go 2 F_n08r11 (pp F_n08r11) (ps F_n08r11) 253 4841 I_n08r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w42 : PLift ((go 2 F_n08r11 (pp F_n08r11) (ps F_n08r11) 4841 0 I_n08r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n10 : Ext F_n08r11 253 0 2 :=
  (ext_split (runD V_n08r11.down c_n08w41.down (by decide) (by decide)) (runD V_n08r11.down c_n08w42.down (by decide) (by decide)))

private def F_n08r12 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (251, 3)]
private def I_n08r12 : List (ℕ × ℕ) := [(0, 1), (3, 181598944398540), (181598944398542, 181598944398543), (181718211065265, 181718211065266), (181718211065268, 363317155463805), (363317155463807, 363317155463808)]
private def V_n08r12 : PLift (RootOK F_n08r12 I_n08r12 = true) := ⟨by decide +kernel⟩
private def c_n08w43 : PLift ((go 2 F_n08r12 (pp F_n08r12) (ps F_n08r12) 253 0 I_n08r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n11 : Ext F_n08r12 253 0 2 :=
  (runD V_n08r12.down c_n08w43.down (by decide) (by decide))

private def c_n08w44 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 253 257 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r13 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (257, 1)]
private def I_n08r13 : List (ℕ × ℕ) := [(0, 1), (3, 2950740258), (2950740260, 2950740261), (2953319355, 2953319356), (2953319358, 5904059613), (5904059615, 5904059616)]
private def V_n08r13 : PLift (RootOK F_n08r13 I_n08r13 = true) := ⟨by decide +kernel⟩
private def c_n08w45 : PLift ((go 2 F_n08r13 (pp F_n08r13) (ps F_n08r13) 259 3623 I_n08r13 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w46 : PLift ((go 2 F_n08r13 (pp F_n08r13) (ps F_n08r13) 3623 0 I_n08r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n12 : Ext F_n08r13 259 0 2 :=
  (ext_split (runD V_n08r13.down c_n08w45.down (by decide) (by decide)) (runD V_n08r13.down c_n08w46.down (by decide) (by decide)))

private def F_n08r14 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (257, 2)]
private def I_n08r14 : List (ℕ × ℕ) := [(0, 1), (3, 758363131026), (758363131028, 758363131029), (759003074235, 759003074236), (759003074238, 1517366205261), (1517366205263, 1517366205264)]
private def V_n08r14 : PLift (RootOK F_n08r14 I_n08r14 = true) := ⟨by decide +kernel⟩
private def c_n08w47 : PLift ((go 2 F_n08r14 (pp F_n08r14) (ps F_n08r14) 259 4179 I_n08r14 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w48 : PLift ((go 2 F_n08r14 (pp F_n08r14) (ps F_n08r14) 4179 0 I_n08r14 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n13 : Ext F_n08r14 259 0 2 :=
  (ext_split (runD V_n08r14.down c_n08w47.down (by decide) (by decide)) (runD V_n08r14.down c_n08w48.down (by decide) (by decide)))

private def F_n08r15 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (257, 3)]
private def I_n08r15 : List (ℕ × ℕ) := [(0, 1), (3, 194899347558402), (194899347558404, 194899347558405), (195063790078395, 195063790078396), (195063790078398, 389963137636797), (389963137636799, 389963137636800)]
private def V_n08r15 : PLift (RootOK F_n08r15 I_n08r15 = true) := ⟨by decide +kernel⟩
private def c_n08w49 : PLift ((go 2 F_n08r15 (pp F_n08r15) (ps F_n08r15) 259 0 I_n08r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n14 : Ext F_n08r15 259 0 2 :=
  (runD V_n08r15.down c_n08w49.down (by decide) (by decide))

private def c_n08w50 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 259 263 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r16 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (263, 1)]
private def I_n08r16 : List (ℕ × ℕ) := [(0, 1), (3, 3019094880), (3019094882, 3019094883), (3022268445, 3022268446), (3022268448, 6041363325), (6041363327, 6041363328)]
private def V_n08r16 : PLift (RootOK F_n08r16 I_n08r16 = true) := ⟨by decide +kernel⟩
private def c_n08w51 : PLift ((go 2 F_n08r16 (pp F_n08r16) (ps F_n08r16) 265 3221 I_n08r16 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w52 : PLift ((go 2 F_n08r16 (pp F_n08r16) (ps F_n08r16) 3221 0 I_n08r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n15 : Ext F_n08r16 265 0 2 :=
  (ext_split (runD V_n08r16.down c_n08w51.down (by decide) (by decide)) (runD V_n08r16.down c_n08w52.down (by decide) (by decide)))

private def F_n08r17 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (263, 2)]
private def I_n08r17 : List (ℕ × ℕ) := [(0, 1), (3, 794044838178), (794044838180, 794044838181), (794856601035, 794856601036), (794856601038, 1588901439213), (1588901439215, 1588901439216)]
private def V_n08r17 : PLift (RootOK F_n08r17 I_n08r17 = true) := ⟨by decide +kernel⟩
private def c_n08w53 : PLift ((go 2 F_n08r17 (pp F_n08r17) (ps F_n08r17) 265 3697 I_n08r17 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w54 : PLift ((go 2 F_n08r17 (pp F_n08r17) (ps F_n08r17) 3697 0 I_n08r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n16 : Ext F_n08r17 265 0 2 :=
  (ext_split (runD V_n08r17.down c_n08w53.down (by decide) (by decide)) (runD V_n08r17.down c_n08w54.down (by decide) (by decide)))

private def F_n08r18 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (263, 3)]
private def I_n08r18 : List (ℕ × ℕ) := [(0, 1), (3, 208833815325552), (208833815325554, 208833815325555), (209047286072205, 209047286072206), (209047286072208, 417881101397757), (417881101397759, 417881101397760)]
private def V_n08r18 : PLift (RootOK F_n08r18 I_n08r18 = true) := ⟨by decide +kernel⟩
private def c_n08w55 : PLift ((go 2 F_n08r18 (pp F_n08r18) (ps F_n08r18) 265 0 I_n08r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n17 : Ext F_n08r18 265 0 2 :=
  (runD V_n08r18.down c_n08w55.down (by decide) (by decide))

private def c_n08w56 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 265 269 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r19 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (269, 1)]
private def I_n08r19 : List (ℕ × ℕ) := [(0, 1), (3, 3087449502), (3087449504, 3087449505), (3091217535, 3091217536), (3091217538, 6178667037), (6178667039, 6178667040)]
private def V_n08r19 : PLift (RootOK F_n08r19 I_n08r19 = true) := ⟨by decide +kernel⟩
private def c_n08w57 : PLift ((go 2 F_n08r19 (pp F_n08r19) (ps F_n08r19) 271 2957 I_n08r19 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w58 : PLift ((go 2 F_n08r19 (pp F_n08r19) (ps F_n08r19) 2957 0 I_n08r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n18 : Ext F_n08r19 271 0 2 :=
  (ext_split (runD V_n08r19.down c_n08w57.down (by decide) (by decide)) (runD V_n08r19.down c_n08w58.down (by decide) (by decide)))

private def F_n08r20 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (269, 2)]
private def I_n08r20 : List (ℕ × ℕ) := [(0, 1), (3, 830546800794), (830546800796, 830546800797), (831537516915, 831537516916), (831537516918, 1662084317709), (1662084317711, 1662084317712)]
private def V_n08r20 : PLift (RootOK F_n08r20 I_n08r20 = true) := ⟨by decide +kernel⟩
private def c_n08w59 : PLift ((go 2 F_n08r20 (pp F_n08r20) (ps F_n08r20) 271 0 I_n08r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n19 : Ext F_n08r20 271 0 2 :=
  (runD V_n08r20.down c_n08w59.down (by decide) (by decide))

private def F_n08r21 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (269, 3)]
private def I_n08r21 : List (ℕ × ℕ) := [(0, 1), (3, 223417112298342), (223417112298344, 223417112298345), (223683592050135, 223683592050136), (223683592050138, 447100704348477), (447100704348479, 447100704348480)]
private def V_n08r21 : PLift (RootOK F_n08r21 I_n08r21 = true) := ⟨by decide +kernel⟩
private def c_n08w60 : PLift ((go 2 F_n08r21 (pp F_n08r21) (ps F_n08r21) 271 0 I_n08r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n20 : Ext F_n08r21 271 0 2 :=
  (runD V_n08r21.down c_n08w60.down (by decide) (by decide))

private def F_n08r22 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (271, 1)]
private def I_n08r22 : List (ℕ × ℕ) := [(0, 1), (3, 3110234376), (3110234378, 3110234379), (3114200565, 3114200566), (3114200568, 6224434941), (6224434943, 6224434944)]
private def V_n08r22 : PLift (RootOK F_n08r22 I_n08r22 = true) := ⟨by decide +kernel⟩
private def c_n08w61 : PLift ((go 2 F_n08r22 (pp F_n08r22) (ps F_n08r22) 273 2861 I_n08r22 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w62 : PLift ((go 2 F_n08r22 (pp F_n08r22) (ps F_n08r22) 2861 0 I_n08r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n21 : Ext F_n08r22 273 0 2 :=
  (ext_split (runD V_n08r22.down c_n08w61.down (by decide) (by decide)) (runD V_n08r22.down c_n08w62.down (by decide) (by decide)))

private def F_n08r23 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (271, 2)]
private def I_n08r23 : List (ℕ × ℕ) := [(0, 1), (3, 842896400658), (842896400660, 842896400661), (843948353115, 843948353116), (843948353118, 1686844753773), (1686844753775, 1686844753776)]
private def V_n08r23 : PLift (RootOK F_n08r23 I_n08r23 = true) := ⟨by decide +kernel⟩
private def c_n08w63 : PLift ((go 2 F_n08r23 (pp F_n08r23) (ps F_n08r23) 273 0 I_n08r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n22 : Ext F_n08r23 273 0 2 :=
  (runD V_n08r23.down c_n08w63.down (by decide) (by decide))

private def F_n08r24 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (271, 3)]
private def I_n08r24 : List (ℕ × ℕ) := [(0, 1), (3, 228424947463080), (228424947463082, 228424947463083), (228710003694165, 228710003694166), (228710003694168, 457134951157245), (457134951157247, 457134951157248)]
private def V_n08r24 : PLift (RootOK F_n08r24 I_n08r24 = true) := ⟨by decide +kernel⟩
private def c_n08w64 : PLift ((go 2 F_n08r24 (pp F_n08r24) (ps F_n08r24) 273 0 I_n08r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n23 : Ext F_n08r24 273 0 2 :=
  (runD V_n08r24.down c_n08w64.down (by decide) (by decide))

private def c_n08w65 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 273 277 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r25 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (277, 1)]
private def I_n08r25 : List (ℕ × ℕ) := [(0, 1), (3, 3178588998), (3178589000, 3178589001), (3183149655, 3183149656), (3183149658, 6361738653), (6361738655, 6361738656)]
private def V_n08r25 : PLift (RootOK F_n08r25 I_n08r25 = true) := ⟨by decide +kernel⟩
private def c_n08w66 : PLift ((go 2 F_n08r25 (pp F_n08r25) (ps F_n08r25) 279 2693 I_n08r25 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w67 : PLift ((go 2 F_n08r25 (pp F_n08r25) (ps F_n08r25) 2693 0 I_n08r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n24 : Ext F_n08r25 279 0 2 :=
  (ext_split (runD V_n08r25.down c_n08w66.down (by decide) (by decide)) (runD V_n08r25.down c_n08w67.down (by decide) (by decide)))

private def F_n08r26 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (277, 2)]
private def I_n08r26 : List (ℕ × ℕ) := [(0, 1), (3, 880492037226), (880492037228, 880492037229), (881732454435, 881732454436), (881732454438, 1762224491661), (1762224491663, 1762224491664)]
private def V_n08r26 : PLift (RootOK F_n08r26 I_n08r26 = true) := ⟨by decide +kernel⟩
private def c_n08w68 : PLift ((go 2 F_n08r26 (pp F_n08r26) (ps F_n08r26) 279 0 I_n08r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n25 : Ext F_n08r26 279 0 2 :=
  (runD V_n08r26.down c_n08w68.down (by decide) (by decide))

private def F_n08r27 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (277, 3)]
private def I_n08r27 : List (ℕ × ℕ) := [(0, 1), (3, 243896317196382), (243896317196384, 243896317196385), (244239889878495, 244239889878496), (244239889878498, 488136207074877), (488136207074879, 488136207074880)]
private def V_n08r27 : PLift (RootOK F_n08r27 I_n08r27 = true) := ⟨by decide +kernel⟩
private def c_n08w69 : PLift ((go 2 F_n08r27 (pp F_n08r27) (ps F_n08r27) 279 0 I_n08r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n26 : Ext F_n08r27 279 0 2 :=
  (runD V_n08r27.down c_n08w69.down (by decide) (by decide))

private def c_n08w70 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 279 281 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r28 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (281, 1)]
private def I_n08r28 : List (ℕ × ℕ) := [(0, 1), (3, 3224158746), (3224158748, 3224158749), (3229115715, 3229115716), (3229115718, 6453274461), (6453274463, 6453274464)]
private def V_n08r28 : PLift (RootOK F_n08r28 I_n08r28 = true) := ⟨by decide +kernel⟩
private def c_n08w71 : PLift ((go 2 F_n08r28 (pp F_n08r28) (ps F_n08r28) 283 0 I_n08r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n27 : Ext F_n08r28 283 0 2 :=
  (runD V_n08r28.down c_n08w71.down (by decide) (by decide))

private def F_n08r29 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (281, 2)]
private def I_n08r29 : List (ℕ × ℕ) := [(0, 1), (3, 906011492418), (906011492420, 906011492421), (907381515915, 907381515916), (907381515918, 1813393008333), (1813393008335, 1813393008336)]
private def V_n08r29 : PLift (RootOK F_n08r29 I_n08r29 = true) := ⟨by decide +kernel⟩
private def c_n08w72 : PLift ((go 2 F_n08r29 (pp F_n08r29) (ps F_n08r29) 283 0 I_n08r29 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n28 : Ext F_n08r29 283 0 2 :=
  (runD V_n08r29.down c_n08w72.down (by decide) (by decide))

private def F_n08r30 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (281, 3)]
private def I_n08r30 : List (ℕ × ℕ) := [(0, 1), (3, 254589252254250), (254589252254252, 254589252254253), (254974205972115, 254974205972116), (254974205972118, 509563458226365), (509563458226367, 509563458226368)]
private def V_n08r30 : PLift (RootOK F_n08r30 I_n08r30 = true) := ⟨by decide +kernel⟩
private def c_n08w73 : PLift ((go 2 F_n08r30 (pp F_n08r30) (ps F_n08r30) 283 0 I_n08r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n29 : Ext F_n08r30 283 0 2 :=
  (runD V_n08r30.down c_n08w73.down (by decide) (by decide))

private def F_n08r31 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (283, 1)]
private def I_n08r31 : List (ℕ × ℕ) := [(0, 1), (3, 3246943620), (3246943622, 3246943623), (3252098745, 3252098746), (3252098748, 6499042365), (6499042367, 6499042368)]
private def V_n08r31 : PLift (RootOK F_n08r31 I_n08r31 = true) := ⟨by decide +kernel⟩
private def c_n08w74 : PLift ((go 2 F_n08r31 (pp F_n08r31) (ps F_n08r31) 285 0 I_n08r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n30 : Ext F_n08r31 285 0 2 :=
  (runD V_n08r31.down c_n08w74.down (by decide) (by decide))

private def F_n08r32 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (283, 2)]
private def I_n08r32 : List (ℕ × ℕ) := [(0, 1), (3, 918907929258), (918907929260, 918907929261), (920343944835, 920343944836), (920343944838, 1839251874093), (1839251874095, 1839251874096)]
private def V_n08r32 : PLift (RootOK F_n08r32 I_n08r32 = true) := ⟨by decide +kernel⟩
private def c_n08w75 : PLift ((go 2 F_n08r32 (pp F_n08r32) (ps F_n08r32) 285 0 I_n08r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n31 : Ext F_n08r32 285 0 2 :=
  (runD V_n08r32.down c_n08w75.down (by decide) (by decide))

private def F_n08r33 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (283, 3)]
private def I_n08r33 : List (ℕ × ℕ) := [(0, 1), (3, 260050966864812), (260050966864814, 260050966864815), (260457336388305, 260457336388306), (260457336388308, 520508303253117), (520508303253119, 520508303253120)]
private def V_n08r33 : PLift (RootOK F_n08r33 I_n08r33 = true) := ⟨by decide +kernel⟩
private def c_n08w76 : PLift ((go 2 F_n08r33 (pp F_n08r33) (ps F_n08r33) 285 0 I_n08r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n32 : Ext F_n08r33 285 0 2 :=
  (runD V_n08r33.down c_n08w76.down (by decide) (by decide))

private def c_n08w77 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 285 293 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r34 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (293, 1)]
private def I_n08r34 : List (ℕ × ℕ) := [(0, 1), (3, 3360867990), (3360867992, 3360867993), (3367013895, 3367013896), (3367013898, 6727881885), (6727881887, 6727881888)]
private def V_n08r34 : PLift (RootOK F_n08r34 I_n08r34 = true) := ⟨by decide +kernel⟩
private def c_n08w78 : PLift ((go 2 F_n08r34 (pp F_n08r34) (ps F_n08r34) 295 0 I_n08r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n33 : Ext F_n08r34 295 0 2 :=
  (runD V_n08r34.down c_n08w78.down (by decide) (by decide))

private def F_n08r35 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (293, 2)]
private def I_n08r35 : List (ℕ × ℕ) := [(0, 1), (3, 984757205898), (984757205900, 984757205901), (986535071235, 986535071236), (986535071238, 1971292277133), (1971292277135, 1971292277136)]
private def V_n08r35 : PLift (RootOK F_n08r35 I_n08r35 = true) := ⟨by decide +kernel⟩
private def c_n08w79 : PLift ((go 2 F_n08r35 (pp F_n08r35) (ps F_n08r35) 295 0 I_n08r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n34 : Ext F_n08r35 295 0 2 :=
  (runD V_n08r35.down c_n08w79.down (by decide) (by decide))

private def F_n08r36 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (293, 3)]
private def I_n08r36 : List (ℕ × ℕ) := [(0, 1), (3, 288533884212942), (288533884212944, 288533884212945), (289054775871855, 289054775871856), (289054775871858, 577588660084797), (577588660084799, 577588660084800)]
private def V_n08r36 : PLift (RootOK F_n08r36 I_n08r36 = true) := ⟨by decide +kernel⟩
private def c_n08w80 : PLift ((go 2 F_n08r36 (pp F_n08r36) (ps F_n08r36) 295 0 I_n08r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n35 : Ext F_n08r36 295 0 2 :=
  (runD V_n08r36.down c_n08w80.down (by decide) (by decide))

private def c_n08w81 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 295 307 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r37 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (307, 1)]
private def I_n08r37 : List (ℕ × ℕ) := [(0, 1), (3, 3520362108), (3520362110, 3520362111), (3527895105, 3527895106), (3527895108, 7048257213), (7048257215, 7048257216)]
private def V_n08r37 : PLift (RootOK F_n08r37 I_n08r37 = true) := ⟨by decide +kernel⟩
private def c_n08w82 : PLift ((go 2 F_n08r37 (pp F_n08r37) (ps F_n08r37) 309 0 I_n08r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n36 : Ext F_n08r37 309 0 2 :=
  (runD V_n08r37.down c_n08w82.down (by decide) (by decide))

private def F_n08r38 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (307, 2)]
private def I_n08r38 : List (ℕ × ℕ) := [(0, 1), (3, 1080774052026), (1080774052028, 1080774052029), (1083063797235, 1083063797236), (1083063797238, 2163837849261), (2163837849263, 2163837849264)]
private def V_n08r38 : PLift (RootOK F_n08r38 I_n08r38 = true) := ⟨by decide +kernel⟩
private def c_n08w83 : PLift ((go 2 F_n08r38 (pp F_n08r38) (ps F_n08r38) 309 0 I_n08r38 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n37 : Ext F_n08r38 309 0 2 :=
  (runD V_n08r38.down c_n08w83.down (by decide) (by decide))

private def F_n08r39 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (307, 3)]
private def I_n08r39 : List (ℕ × ℕ) := [(0, 1), (3, 331797656856852), (331797656856854, 331797656856855), (332500585751145, 332500585751146), (332500585751148, 664298242607997), (664298242607999, 664298242608000)]
private def V_n08r39 : PLift (RootOK F_n08r39 I_n08r39 = true) := ⟨by decide +kernel⟩
private def c_n08w84 : PLift ((go 2 F_n08r39 (pp F_n08r39) (ps F_n08r39) 309 0 I_n08r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n38 : Ext F_n08r39 309 0 2 :=
  (runD V_n08r39.down c_n08w84.down (by decide) (by decide))

private def c_n08w85 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 309 311 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r40 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (311, 1)]
private def I_n08r40 : List (ℕ × ℕ) := [(0, 1), (3, 3565931856), (3565931858, 3565931859), (3573861165, 3573861166), (3573861168, 7139793021), (7139793023, 7139793024)]
private def V_n08r40 : PLift (RootOK F_n08r40 I_n08r40 = true) := ⟨by decide +kernel⟩
private def c_n08w86 : PLift ((go 2 F_n08r40 (pp F_n08r40) (ps F_n08r40) 313 0 I_n08r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n39 : Ext F_n08r40 313 0 2 :=
  (runD V_n08r40.down c_n08w86.down (by decide) (by decide))

private def F_n08r41 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (311, 2)]
private def I_n08r41 : List (ℕ × ℕ) := [(0, 1), (3, 1109027692098), (1109027692100, 1109027692101), (1111470822315, 1111470822316), (1111470822318, 2220498514413), (2220498514415, 2220498514416)]
private def V_n08r41 : PLift (RootOK F_n08r41 I_n08r41 = true) := ⟨by decide +kernel⟩
private def c_n08w87 : PLift ((go 2 F_n08r41 (pp F_n08r41) (ps F_n08r41) 313 0 I_n08r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n40 : Ext F_n08r41 313 0 2 :=
  (runD V_n08r41.down c_n08w87.down (by decide) (by decide))

private def F_n08r42 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (311, 3)]
private def I_n08r42 : List (ℕ × ℕ) := [(0, 1), (3, 344907635127360), (344907635127362, 344907635127363), (345667425739965, 345667425739966), (345667425739968, 690575060867325), (690575060867327, 690575060867328)]
private def V_n08r42 : PLift (RootOK F_n08r42 I_n08r42 = true) := ⟨by decide +kernel⟩
private def c_n08w88 : PLift ((go 2 F_n08r42 (pp F_n08r42) (ps F_n08r42) 313 0 I_n08r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n41 : Ext F_n08r42 313 0 2 :=
  (runD V_n08r42.down c_n08w88.down (by decide) (by decide))

private def F_n08r43 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (313, 1)]
private def I_n08r43 : List (ℕ × ℕ) := [(0, 1), (3, 3588716730), (3588716732, 3588716733), (3596844195, 3596844196), (3596844198, 7185560925), (7185560927, 7185560928)]
private def V_n08r43 : PLift (RootOK F_n08r43 I_n08r43 = true) := ⟨by decide +kernel⟩
private def c_n08w89 : PLift ((go 2 F_n08r43 (pp F_n08r43) (ps F_n08r43) 315 0 I_n08r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n42 : Ext F_n08r43 315 0 2 :=
  (runD V_n08r43.down c_n08w89.down (by decide) (by decide))

private def F_n08r44 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (313, 2)]
private def I_n08r44 : List (ℕ × ℕ) := [(0, 1), (3, 1123291221378), (1123291221380, 1123291221381), (1125812233035, 1125812233036), (1125812233038, 2249103454413), (2249103454415, 2249103454416)]
private def V_n08r44 : PLift (RootOK F_n08r44 I_n08r44 = true) := ⟨by decide +kernel⟩
private def c_n08w90 : PLift ((go 2 F_n08r44 (pp F_n08r44) (ps F_n08r44) 315 0 I_n08r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n43 : Ext F_n08r44 315 0 2 :=
  (runD V_n08r44.down c_n08w90.down (by decide) (by decide))

private def F_n08r45 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (313, 3)]
private def I_n08r45 : List (ℕ × ℕ) := [(0, 1), (3, 351590175176202), (351590175176204, 351590175176205), (352379228939955, 352379228939956), (352379228939958, 703969404116157), (703969404116159, 703969404116160)]
private def V_n08r45 : PLift (RootOK F_n08r45 I_n08r45 = true) := ⟨by decide +kernel⟩
private def c_n08w91 : PLift ((go 2 F_n08r45 (pp F_n08r45) (ps F_n08r45) 315 0 I_n08r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n44 : Ext F_n08r45 315 0 2 :=
  (runD V_n08r45.down c_n08w91.down (by decide) (by decide))

private def c_n08w92 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 315 317 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r46 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (317, 1)]
private def I_n08r46 : List (ℕ × ℕ) := [(0, 1), (3, 3634286478), (3634286480, 3634286481), (3642810255, 3642810256), (3642810258, 7277096733), (7277096735, 7277096736)]
private def V_n08r46 : PLift (RootOK F_n08r46 I_n08r46 = true) := ⟨by decide +kernel⟩
private def c_n08w93 : PLift ((go 2 F_n08r46 (pp F_n08r46) (ps F_n08r46) 319 0 I_n08r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n45 : Ext F_n08r46 319 0 2 :=
  (runD V_n08r46.down c_n08w93.down (by decide) (by decide))

private def F_n08r47 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (317, 2)]
private def I_n08r47 : List (ℕ × ℕ) := [(0, 1), (3, 1152091698426), (1152091698428, 1152091698429), (1154770850835, 1154770850836), (1154770850838, 2306862549261), (2306862549263, 2306862549264)]
private def V_n08r47 : PLift (RootOK F_n08r47 I_n08r47 = true) := ⟨by decide +kernel⟩
private def c_n08w94 : PLift ((go 2 F_n08r47 (pp F_n08r47) (ps F_n08r47) 319 0 I_n08r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n46 : Ext F_n08r47 319 0 2 :=
  (runD V_n08r47.down c_n08w94.down (by decide) (by decide))

private def F_n08r48 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (317, 3)]
private def I_n08r48 : List (ℕ × ℕ) := [(0, 1), (3, 365213091285942), (365213091285944, 365213091285945), (366062359714695, 366062359714696), (366062359714698, 731275451000637), (731275451000639, 731275451000640)]
private def V_n08r48 : PLift (RootOK F_n08r48 I_n08r48 = true) := ⟨by decide +kernel⟩
private def c_n08w95 : PLift ((go 2 F_n08r48 (pp F_n08r48) (ps F_n08r48) 319 0 I_n08r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n47 : Ext F_n08r48 319 0 2 :=
  (runD V_n08r48.down c_n08w95.down (by decide) (by decide))

private def c_n08w96 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 319 331 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r49 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (331, 1)]
private def I_n08r49 : List (ℕ × ℕ) := [(0, 1), (3, 3793780596), (3793780598, 3793780599), (3803691465, 3803691466), (3803691468, 7597472061), (7597472063, 7597472064)]
private def V_n08r49 : PLift (RootOK F_n08r49 I_n08r49 = true) := ⟨by decide +kernel⟩
private def c_n08w97 : PLift ((go 2 F_n08r49 (pp F_n08r49) (ps F_n08r49) 333 0 I_n08r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n48 : Ext F_n08r49 333 0 2 :=
  (runD V_n08r49.down c_n08w97.down (by decide) (by decide))

private def F_n08r50 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (331, 2)]
private def I_n08r50 : List (ℕ × ℕ) := [(0, 1), (3, 1255764262218), (1255764262220, 1255764262221), (1259021874915, 1259021874916), (1259021874918, 2514786137133), (2514786137135, 2514786137136)]
private def V_n08r50 : PLift (RootOK F_n08r50 I_n08r50 = true) := ⟨by decide +kernel⟩
private def c_n08w98 : PLift ((go 2 F_n08r50 (pp F_n08r50) (ps F_n08r50) 333 0 I_n08r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n49 : Ext F_n08r50 333 0 2 :=
  (runD V_n08r50.down c_n08w98.down (by decide) (by decide))

private def F_n08r51 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (331, 3)]
private def I_n08r51 : List (ℕ × ℕ) := [(0, 1), (3, 415657993679100), (415657993679102, 415657993679103), (416736240596865, 416736240596866), (416736240596868, 832394234275965), (832394234275967, 832394234275968)]
private def V_n08r51 : PLift (RootOK F_n08r51 I_n08r51 = true) := ⟨by decide +kernel⟩
private def c_n08w99 : PLift ((go 2 F_n08r51 (pp F_n08r51) (ps F_n08r51) 333 0 I_n08r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n50 : Ext F_n08r51 333 0 2 :=
  (runD V_n08r51.down c_n08w99.down (by decide) (by decide))

private def c_n08w100 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 333 337 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r52 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (337, 1)]
private def I_n08r52 : List (ℕ × ℕ) := [(0, 1), (3, 3862135218), (3862135220, 3862135221), (3872640555, 3872640556), (3872640558, 7734775773), (7734775775, 7734775776)]
private def V_n08r52 : PLift (RootOK F_n08r52 I_n08r52 = true) := ⟨by decide +kernel⟩
private def c_n08w101 : PLift ((go 2 F_n08r52 (pp F_n08r52) (ps F_n08r52) 339 0 I_n08r52 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n51 : Ext F_n08r52 339 0 2 :=
  (runD V_n08r52.down c_n08w101.down (by decide) (by decide))

private def F_n08r53 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (337, 2)]
private def I_n08r53 : List (ℕ × ℕ) := [(0, 1), (3, 1301562453426), (1301562453428, 1301562453429), (1305079867035, 1305079867036), (1305079867038, 2606642320461), (2606642320463, 2606642320464)]
private def V_n08r53 : PLift (RootOK F_n08r53 I_n08r53 = true) := ⟨by decide +kernel⟩
private def c_n08w102 : PLift ((go 2 F_n08r53 (pp F_n08r53) (ps F_n08r53) 339 0 I_n08r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n52 : Ext F_n08r53 339 0 2 :=
  (runD V_n08r53.down c_n08w102.down (by decide) (by decide))

private def F_n08r54 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (337, 3)]
private def I_n08r54 : List (ℕ × ℕ) := [(0, 1), (3, 438626569689522), (438626569689524, 438626569689525), (439811915190795, 439811915190796), (439811915190798, 878438484880317), (878438484880319, 878438484880320)]
private def V_n08r54 : PLift (RootOK F_n08r54 I_n08r54 = true) := ⟨by decide +kernel⟩
private def c_n08w103 : PLift ((go 2 F_n08r54 (pp F_n08r54) (ps F_n08r54) 339 0 I_n08r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n53 : Ext F_n08r54 339 0 2 :=
  (runD V_n08r54.down c_n08w103.down (by decide) (by decide))

private def c_n08w104 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 339 347 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r55 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (347, 1)]
private def I_n08r55 : List (ℕ × ℕ) := [(0, 1), (3, 3976059588), (3976059590, 3976059591), (3987555705, 3987555706), (3987555708, 7963615293), (7963615295, 7963615296)]
private def V_n08r55 : PLift (RootOK F_n08r55 I_n08r55 = true) := ⟨by decide +kernel⟩
private def c_n08w105 : PLift ((go 2 F_n08r55 (pp F_n08r55) (ps F_n08r55) 349 0 I_n08r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n54 : Ext F_n08r55 349 0 2 :=
  (runD V_n08r55.down c_n08w105.down (by decide) (by decide))

private def F_n08r56 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (347, 2)]
private def I_n08r56 : List (ℕ × ℕ) := [(0, 1), (3, 1379715562026), (1379715562028, 1379715562029), (1383681829635, 1383681829636), (1383681829638, 2763397391661), (2763397391663, 2763397391664)]
private def V_n08r56 : PLift (RootOK F_n08r56 I_n08r56 = true) := ⟨by decide +kernel⟩
private def c_n08w106 : PLift ((go 2 F_n08r56 (pp F_n08r56) (ps F_n08r56) 349 0 I_n08r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n55 : Ext F_n08r56 349 0 2 :=
  (runD V_n08r56.down c_n08w106.down (by decide) (by decide))

private def F_n08r57 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (347, 3)]
private def I_n08r57 : List (ℕ × ℕ) := [(0, 1), (3, 478761322908012), (478761322908014, 478761322908015), (480137594883345, 480137594883346), (480137594883348, 958898917791357), (958898917791359, 958898917791360)]
private def V_n08r57 : PLift (RootOK F_n08r57 I_n08r57 = true) := ⟨by decide +kernel⟩
private def c_n08w107 : PLift ((go 2 F_n08r57 (pp F_n08r57) (ps F_n08r57) 349 0 I_n08r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n56 : Ext F_n08r57 349 0 2 :=
  (runD V_n08r57.down c_n08w107.down (by decide) (by decide))

private def F_n08r58 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (349, 1)]
private def I_n08r58 : List (ℕ × ℕ) := [(0, 1), (3, 3998844462), (3998844464, 3998844465), (4010538735, 4010538736), (4010538738, 8009383197), (8009383199, 8009383200)]
private def V_n08r58 : PLift (RootOK F_n08r58 I_n08r58 = true) := ⟨by decide +kernel⟩
private def c_n08w108 : PLift ((go 2 F_n08r58 (pp F_n08r58) (ps F_n08r58) 351 0 I_n08r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n57 : Ext F_n08r58 351 0 2 :=
  (runD V_n08r58.down c_n08w108.down (by decide) (by decide))

private def F_n08r59 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (349, 2)]
private def I_n08r59 : List (ℕ × ℕ) := [(0, 1), (3, 1395619602234), (1395619602236, 1395619602237), (1399678018515, 1399678018516), (1399678018518, 2795297620749), (2795297620751, 2795297620752)]
private def V_n08r59 : PLift (RootOK F_n08r59 I_n08r59 = true) := ⟨by decide +kernel⟩
private def c_n08w109 : PLift ((go 2 F_n08r59 (pp F_n08r59) (ps F_n08r59) 351 0 I_n08r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n58 : Ext F_n08r59 351 0 2 :=
  (runD V_n08r59.down c_n08w109.down (by decide) (by decide))

private def F_n08r60 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (349, 3)]
private def I_n08r60 : List (ℕ × ℕ) := [(0, 1), (3, 487071264064662), (487071264064664, 487071264064665), (488487628461735, 488487628461736), (488487628461738, 975558892526397), (975558892526399, 975558892526400)]
private def V_n08r60 : PLift (RootOK F_n08r60 I_n08r60 = true) := ⟨by decide +kernel⟩
private def c_n08w110 : PLift ((go 2 F_n08r60 (pp F_n08r60) (ps F_n08r60) 351 0 I_n08r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n59 : Ext F_n08r60 351 0 2 :=
  (runD V_n08r60.down c_n08w110.down (by decide) (by decide))

private def c_n08w111 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 351 353 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r61 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (353, 1)]
private def I_n08r61 : List (ℕ × ℕ) := [(0, 1), (3, 4044414210), (4044414212, 4044414213), (4056504795, 4056504796), (4056504798, 8100919005), (8100919007, 8100919008)]
private def V_n08r61 : PLift (RootOK F_n08r61 I_n08r61 = true) := ⟨by decide +kernel⟩
private def c_n08w112 : PLift ((go 2 F_n08r61 (pp F_n08r61) (ps F_n08r61) 355 0 I_n08r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n60 : Ext F_n08r61 355 0 2 :=
  (runD V_n08r61.down c_n08w112.down (by decide) (by decide))

private def F_n08r62 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (353, 2)]
private def I_n08r62 : List (ℕ × ℕ) := [(0, 1), (3, 1427701101138), (1427701101140, 1427701101141), (1431946192635, 1431946192636), (1431946192638, 2859647293773), (2859647293775, 2859647293776)]
private def V_n08r62 : PLift (RootOK F_n08r62 I_n08r62 = true) := ⟨by decide +kernel⟩
private def c_n08w113 : PLift ((go 2 F_n08r62 (pp F_n08r62) (ps F_n08r62) 355 0 I_n08r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n61 : Ext F_n08r62 355 0 2 :=
  (runD V_n08r62.down c_n08w113.down (by decide) (by decide))

private def F_n08r63 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (353, 3)]
private def I_n08r63 : List (ℕ × ℕ) := [(0, 1), (3, 503978511586722), (503978511586724, 503978511586725), (505477006000155, 505477006000156), (505477006000158, 1009455517586877), (1009455517586879, 1009455517586880)]
private def V_n08r63 : PLift (RootOK F_n08r63 I_n08r63 = true) := ⟨by decide +kernel⟩
private def c_n08w114 : PLift ((go 2 F_n08r63 (pp F_n08r63) (ps F_n08r63) 355 0 I_n08r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n62 : Ext F_n08r63 355 0 2 :=
  (runD V_n08r63.down c_n08w114.down (by decide) (by decide))

private def c_n08w115 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 355 359 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r64 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (359, 1)]
private def I_n08r64 : List (ℕ × ℕ) := [(0, 1), (3, 4112768832), (4112768834, 4112768835), (4125453885, 4125453886), (4125453888, 8238222717), (8238222719, 8238222720)]
private def V_n08r64 : PLift (RootOK F_n08r64 I_n08r64 = true) := ⟨by decide +kernel⟩
private def c_n08w116 : PLift ((go 2 F_n08r64 (pp F_n08r64) (ps F_n08r64) 361 0 I_n08r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n63 : Ext F_n08r64 361 0 2 :=
  (runD V_n08r64.down c_n08w116.down (by decide) (by decide))

private def F_n08r65 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (359, 2)]
private def I_n08r65 : List (ℕ × ℕ) := [(0, 1), (3, 1476506895714), (1476506895716, 1476506895717), (1481037944715, 1481037944716), (1481037944718, 2957544840429), (2957544840431, 2957544840432)]
private def V_n08r65 : PLift (RootOK F_n08r65 I_n08r65 = true) := ⟨by decide +kernel⟩
private def c_n08w117 : PLift ((go 2 F_n08r65 (pp F_n08r65) (ps F_n08r65) 361 0 I_n08r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n64 : Ext F_n08r65 361 0 2 :=
  (runD V_n08r65.down c_n08w117.down (by decide) (by decide))

private def F_n08r66 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (359, 3)]
private def I_n08r66 : List (ℕ × ℕ) := [(0, 1), (3, 530065998446352), (530065998446354, 530065998446355), (531692622152685, 531692622152686), (531692622152688, 1061758620599037), (1061758620599039, 1061758620599040)]
private def V_n08r66 : PLift (RootOK F_n08r66 I_n08r66 = true) := ⟨by decide +kernel⟩
private def c_n08w118 : PLift ((go 2 F_n08r66 (pp F_n08r66) (ps F_n08r66) 361 0 I_n08r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n65 : Ext F_n08r66 361 0 2 :=
  (runD V_n08r66.down c_n08w118.down (by decide) (by decide))

private def c_n08w119 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 361 367 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r67 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (367, 1)]
private def I_n08r67 : List (ℕ × ℕ) := [(0, 1), (3, 4203908328), (4203908330, 4203908331), (4217386005, 4217386006), (4217386008, 8421294333), (8421294335, 8421294336)]
private def V_n08r67 : PLift (RootOK F_n08r67 I_n08r67 = true) := ⟨by decide +kernel⟩
private def c_n08w120 : PLift ((go 2 F_n08r67 (pp F_n08r67) (ps F_n08r67) 369 0 I_n08r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n66 : Ext F_n08r67 369 0 2 :=
  (runD V_n08r67.down c_n08w120.down (by decide) (by decide))

private def F_n08r68 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (367, 2)]
private def I_n08r68 : List (ℕ × ℕ) := [(0, 1), (3, 1542857241426), (1542857241428, 1542857241429), (1547780663835, 1547780663836), (1547780663838, 3090637905261), (3090637905263, 3090637905264)]
private def V_n08r68 : PLift (RootOK F_n08r68 I_n08r68 = true) := ⟨by decide +kernel⟩
private def c_n08w121 : PLift ((go 2 F_n08r68 (pp F_n08r68) (ps F_n08r68) 369 0 I_n08r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n67 : Ext F_n08r68 369 0 2 :=
  (runD V_n08r68.down c_n08w121.down (by decide) (by decide))

private def F_n08r69 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (367, 3)]
private def I_n08r69 : List (ℕ × ℕ) := [(0, 1), (3, 566228630488392), (566228630488394, 566228630488395), (568035503627445, 568035503627446), (568035503627448, 1134264134115837), (1134264134115839, 1134264134115840)]
private def V_n08r69 : PLift (RootOK F_n08r69 I_n08r69 = true) := ⟨by decide +kernel⟩
private def c_n08w122 : PLift ((go 2 F_n08r69 (pp F_n08r69) (ps F_n08r69) 369 0 I_n08r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n68 : Ext F_n08r69 369 0 2 :=
  (runD V_n08r69.down c_n08w122.down (by decide) (by decide))

private def c_n08w123 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 369 373 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r70 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (373, 1)]
private def I_n08r70 : List (ℕ × ℕ) := [(0, 1), (3, 4272262950), (4272262952, 4272262953), (4286335095, 4286335096), (4286335098, 8558598045), (8558598047, 8558598048)]
private def V_n08r70 : PLift (RootOK F_n08r70 I_n08r70 = true) := ⟨by decide +kernel⟩
private def c_n08w124 : PLift ((go 2 F_n08r70 (pp F_n08r70) (ps F_n08r70) 375 0 I_n08r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n69 : Ext F_n08r70 375 0 2 :=
  (runD V_n08r70.down c_n08w124.down (by decide) (by decide))

private def F_n08r71 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (373, 2)]
private def I_n08r71 : List (ℕ × ℕ) := [(0, 1), (3, 1593576965418), (1593576965420, 1593576965421), (1598802990435, 1598802990436), (1598802990438, 3192379955853), (3192379955855, 3192379955856)]
private def V_n08r71 : PLift (RootOK F_n08r71 I_n08r71 = true) := ⟨by decide +kernel⟩
private def c_n08w125 : PLift ((go 2 F_n08r71 (pp F_n08r71) (ps F_n08r71) 375 0 I_n08r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n70 : Ext F_n08r71 375 0 2 :=
  (runD V_n08r71.down c_n08w125.down (by decide) (by decide))

private def F_n08r72 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (373, 3)]
private def I_n08r72 : List (ℕ × ℕ) := [(0, 1), (3, 594404230985982), (594404230985984, 594404230985985), (596353515432255, 596353515432256), (596353515432258, 1190757746418237), (1190757746418239, 1190757746418240)]
private def V_n08r72 : PLift (RootOK F_n08r72 I_n08r72 = true) := ⟨by decide +kernel⟩
private def c_n08w126 : PLift ((go 2 F_n08r72 (pp F_n08r72) (ps F_n08r72) 375 0 I_n08r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n71 : Ext F_n08r72 375 0 2 :=
  (runD V_n08r72.down c_n08w126.down (by decide) (by decide))

private def c_n08w127 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 375 379 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r73 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (379, 1)]
private def I_n08r73 : List (ℕ × ℕ) := [(0, 1), (3, 4340617572), (4340617574, 4340617575), (4355284185, 4355284186), (4355284188, 8695901757), (8695901759, 8695901760)]
private def V_n08r73 : PLift (RootOK F_n08r73 I_n08r73 = true) := ⟨by decide +kernel⟩
private def c_n08w128 : PLift ((go 2 F_n08r73 (pp F_n08r73) (ps F_n08r73) 381 0 I_n08r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n72 : Ext F_n08r73 381 0 2 :=
  (runD V_n08r73.down c_n08w128.down (by decide) (by decide))

private def F_n08r74 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (379, 2)]
private def I_n08r74 : List (ℕ × ℕ) := [(0, 1), (3, 1645116944874), (1645116944876, 1645116944877), (1650652706115, 1650652706116), (1650652706118, 3295769650989), (3295769650991, 3295769650992)]
private def V_n08r74 : PLift (RootOK F_n08r74 I_n08r74 = true) := ⟨by decide +kernel⟩
private def c_n08w129 : PLift ((go 2 F_n08r74 (pp F_n08r74) (ps F_n08r74) 381 0 I_n08r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n73 : Ext F_n08r74 381 0 2 :=
  (runD V_n08r74.down c_n08w129.down (by decide) (by decide))

private def F_n08r75 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (379, 3)]
private def I_n08r75 : List (ℕ × ℕ) := [(0, 1), (3, 623499344992332), (623499344992334, 623499344992335), (625597375617585, 625597375617586), (625597375617588, 1249096720609917), (1249096720609919, 1249096720609920)]
private def V_n08r75 : PLift (RootOK F_n08r75 I_n08r75 = true) := ⟨by decide +kernel⟩
private def c_n08w130 : PLift ((go 2 F_n08r75 (pp F_n08r75) (ps F_n08r75) 381 0 I_n08r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n74 : Ext F_n08r75 381 0 2 :=
  (runD V_n08r75.down c_n08w130.down (by decide) (by decide))

private def c_n08w131 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 381 383 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r76 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (383, 1)]
private def I_n08r76 : List (ℕ × ℕ) := [(0, 1), (3, 4386187320), (4386187322, 4386187323), (4401250245, 4401250246), (4401250248, 8787437565), (8787437567, 8787437568)]
private def V_n08r76 : PLift (RootOK F_n08r76 I_n08r76 = true) := ⟨by decide +kernel⟩
private def c_n08w132 : PLift ((go 2 F_n08r76 (pp F_n08r76) (ps F_n08r76) 385 0 I_n08r76 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n75 : Ext F_n08r76 385 0 2 :=
  (runD V_n08r76.down c_n08w132.down (by decide) (by decide))

private def F_n08r77 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (383, 2)]
private def I_n08r77 : List (ℕ × ℕ) := [(0, 1), (3, 1679932628658), (1679932628660, 1679932628661), (1685678843835, 1685678843836), (1685678843838, 3365611472493), (3365611472495, 3365611472496)]
private def V_n08r77 : PLift (RootOK F_n08r77 I_n08r77 = true) := ⟨by decide +kernel⟩
private def c_n08w133 : PLift ((go 2 F_n08r77 (pp F_n08r77) (ps F_n08r77) 385 0 I_n08r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n76 : Ext F_n08r77 385 0 2 :=
  (runD V_n08r77.down c_n08w133.down (by decide) (by decide))

private def F_n08r78 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (383, 3)]
private def I_n08r78 : List (ℕ × ℕ) := [(0, 1), (3, 643414219661112), (643414219661114, 643414219661115), (645614997188805, 645614997188806), (645614997188808, 1289029216849917), (1289029216849919, 1289029216849920)]
private def V_n08r78 : PLift (RootOK F_n08r78 I_n08r78 = true) := ⟨by decide +kernel⟩
private def c_n08w134 : PLift ((go 2 F_n08r78 (pp F_n08r78) (ps F_n08r78) 385 0 I_n08r78 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n77 : Ext F_n08r78 385 0 2 :=
  (runD V_n08r78.down c_n08w134.down (by decide) (by decide))

private def c_n08w135 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 385 389 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r79 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (389, 1)]
private def I_n08r79 : List (ℕ × ℕ) := [(0, 1), (3, 4454541942), (4454541944, 4454541945), (4470199335, 4470199336), (4470199338, 8924741277), (8924741279, 8924741280)]
private def V_n08r79 : PLift (RootOK F_n08r79 I_n08r79 = true) := ⟨by decide +kernel⟩
private def c_n08w136 : PLift ((go 2 F_n08r79 (pp F_n08r79) (ps F_n08r79) 391 0 I_n08r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n78 : Ext F_n08r79 391 0 2 :=
  (runD V_n08r79.down c_n08w136.down (by decide) (by decide))

private def F_n08r80 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (389, 2)]
private def I_n08r80 : List (ℕ × ℕ) := [(0, 1), (3, 1732839700554), (1732839700556, 1732839700557), (1738907541315, 1738907541316), (1738907541318, 3471747241869), (3471747241871, 3471747241872)]
private def V_n08r80 : PLift (RootOK F_n08r80 I_n08r80 = true) := ⟨by decide +kernel⟩
private def c_n08w137 : PLift ((go 2 F_n08r80 (pp F_n08r80) (ps F_n08r80) 391 0 I_n08r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n79 : Ext F_n08r80 391 0 2 :=
  (runD V_n08r80.down c_n08w137.down (by decide) (by decide))

private def F_n08r81 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (389, 3)]
private def I_n08r81 : List (ℕ × ℕ) := [(0, 1), (3, 674074666400622), (674074666400624, 674074666400625), (676435033571535, 676435033571536), (676435033571538, 1350509699972157), (1350509699972159, 1350509699972160)]
private def V_n08r81 : PLift (RootOK F_n08r81 I_n08r81 = true) := ⟨by decide +kernel⟩
private def c_n08w138 : PLift ((go 2 F_n08r81 (pp F_n08r81) (ps F_n08r81) 391 0 I_n08r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n80 : Ext F_n08r81 391 0 2 :=
  (runD V_n08r81.down c_n08w138.down (by decide) (by decide))

private def c_n08w139 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 391 397 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r82 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (397, 1)]
private def I_n08r82 : List (ℕ × ℕ) := [(0, 1), (3, 4545681438), (4545681440, 4545681441), (4562131455, 4562131456), (4562131458, 9107812893), (9107812895, 9107812896)]
private def V_n08r82 : PLift (RootOK F_n08r82 I_n08r82 = true) := ⟨by decide +kernel⟩
private def c_n08w140 : PLift ((go 2 F_n08r82 (pp F_n08r82) (ps F_n08r82) 399 0 I_n08r82 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n81 : Ext F_n08r82 399 0 2 :=
  (runD V_n08r82.down c_n08w140.down (by decide) (by decide))

private def F_n08r83 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (397, 2)]
private def I_n08r83 : List (ℕ × ℕ) := [(0, 1), (3, 1804658416026), (1804658416028, 1804658416029), (1811166187635, 1811166187636), (1811166187638, 3615824603661), (3615824603663, 3615824603664)]
private def V_n08r83 : PLift (RootOK F_n08r83 I_n08r83 = true) := ⟨by decide +kernel⟩
private def c_n08w141 : PLift ((go 2 F_n08r83 (pp F_n08r83) (ps F_n08r83) 399 0 I_n08r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n82 : Ext F_n08r83 399 0 2 :=
  (runD V_n08r83.down c_n08w141.down (by decide) (by decide))

private def F_n08r84 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (397, 3)]
private def I_n08r84 : List (ℕ × ℕ) := [(0, 1), (3, 716449414047462), (716449414047464, 716449414047465), (719032976491095, 719032976491096), (719032976491098, 1435482390538557), (1435482390538559, 1435482390538560)]
private def V_n08r84 : PLift (RootOK F_n08r84 I_n08r84 = true) := ⟨by decide +kernel⟩
private def c_n08w142 : PLift ((go 2 F_n08r84 (pp F_n08r84) (ps F_n08r84) 399 0 I_n08r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n83 : Ext F_n08r84 399 0 2 :=
  (runD V_n08r84.down c_n08w142.down (by decide) (by decide))

private def c_n08w143 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 399 401 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r85 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (401, 1)]
private def I_n08r85 : List (ℕ × ℕ) := [(0, 1), (3, 4591251186), (4591251188, 4591251189), (4608097515, 4608097516), (4608097518, 9199348701), (9199348703, 9199348704)]
private def V_n08r85 : PLift (RootOK F_n08r85 I_n08r85 = true) := ⟨by decide +kernel⟩
private def c_n08w144 : PLift ((go 2 F_n08r85 (pp F_n08r85) (ps F_n08r85) 403 0 I_n08r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n84 : Ext F_n08r85 403 0 2 :=
  (runD V_n08r85.down c_n08w144.down (by decide) (by decide))

private def F_n08r86 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (401, 2)]
private def I_n08r86 : List (ℕ × ℕ) := [(0, 1), (3, 1841114610738), (1841114610740, 1841114610741), (1847847103515, 1847847103516), (1847847103518, 3688961714253), (3688961714255, 3688961714256)]
private def V_n08r86 : PLift (RootOK F_n08r86 I_n08r86 = true) := ⟨by decide +kernel⟩
private def c_n08w145 : PLift ((go 2 F_n08r86 (pp F_n08r86) (ps F_n08r86) 403 0 I_n08r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n85 : Ext F_n08r86 403 0 2 :=
  (runD V_n08r86.down c_n08w145.down (by decide) (by decide))

private def F_n08r87 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (401, 3)]
private def I_n08r87 : List (ℕ × ℕ) := [(0, 1), (3, 738286981791090), (738286981791092, 738286981791093), (740986688509515, 740986688509516), (740986688509518, 1479273670300605), (1479273670300607, 1479273670300608)]
private def V_n08r87 : PLift (RootOK F_n08r87 I_n08r87 = true) := ⟨by decide +kernel⟩
private def c_n08w146 : PLift ((go 2 F_n08r87 (pp F_n08r87) (ps F_n08r87) 403 0 I_n08r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n86 : Ext F_n08r87 403 0 2 :=
  (runD V_n08r87.down c_n08w146.down (by decide) (by decide))

private def c_n08w147 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 403 409 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r88 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (409, 1)]
private def I_n08r88 : List (ℕ × ℕ) := [(0, 1), (3, 4682390682), (4682390684, 4682390685), (4700029635, 4700029636), (4700029638, 9382420317), (9382420319, 9382420320)]
private def V_n08r88 : PLift (RootOK F_n08r88 I_n08r88 = true) := ⟨by decide +kernel⟩
private def c_n08w148 : PLift ((go 2 F_n08r88 (pp F_n08r88) (ps F_n08r88) 411 0 I_n08r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n87 : Ext F_n08r88 411 0 2 :=
  (runD V_n08r88.down c_n08w148.down (by decide) (by decide))

private def F_n08r89 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (409, 2)]
private def I_n08r89 : List (ℕ × ℕ) := [(0, 1), (3, 1915120674114), (1915120674116, 1915120674117), (1922312120715, 1922312120716), (1922312120718, 3837432794829), (3837432794831, 3837432794832)]
private def V_n08r89 : PLift (RootOK F_n08r89 I_n08r89 = true) := ⟨by decide +kernel⟩
private def c_n08w149 : PLift ((go 2 F_n08r89 (pp F_n08r89) (ps F_n08r89) 411 0 I_n08r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n88 : Ext F_n08r89 411 0 2 :=
  (runD V_n08r89.down c_n08w149.down (by decide) (by decide))

private def F_n08r90 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (409, 3)]
private def I_n08r90 : List (ℕ × ℕ) := [(0, 1), (3, 783284378597802), (783284378597804, 783284378597805), (786225657372435, 786225657372436), (786225657372438, 1569510035970237), (1569510035970239, 1569510035970240)]
private def V_n08r90 : PLift (RootOK F_n08r90 I_n08r90 = true) := ⟨by decide +kernel⟩
private def c_n08w150 : PLift ((go 2 F_n08r90 (pp F_n08r90) (ps F_n08r90) 411 0 I_n08r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n89 : Ext F_n08r90 411 0 2 :=
  (runD V_n08r90.down c_n08w150.down (by decide) (by decide))

private def c_n08w151 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 411 419 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r91 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (419, 1)]
private def I_n08r91 : List (ℕ × ℕ) := [(0, 1), (3, 4796315052), (4796315054, 4796315055), (4814944785, 4814944786), (4814944788, 9611259837), (9611259839, 9611259840)]
private def V_n08r91 : PLift (RootOK F_n08r91 I_n08r91 = true) := ⟨by decide +kernel⟩
private def c_n08w152 : PLift ((go 2 F_n08r91 (pp F_n08r91) (ps F_n08r91) 421 0 I_n08r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n90 : Ext F_n08r91 421 0 2 :=
  (runD V_n08r91.down c_n08w152.down (by decide) (by decide))

private def F_n08r92 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (419, 2)]
private def I_n08r92 : List (ℕ × ℕ) := [(0, 1), (3, 2009678891994), (2009678891996, 2009678891997), (2017461864915, 2017461864916), (2017461864918, 4027140756909), (4027140756911, 4027140756912)]
private def V_n08r92 : PLift (RootOK F_n08r92 I_n08r92 = true) := ⟨by decide +kernel⟩
private def c_n08w153 : PLift ((go 2 F_n08r92 (pp F_n08r92) (ps F_n08r92) 421 0 I_n08r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n91 : Ext F_n08r92 421 0 2 :=
  (runD V_n08r92.down c_n08w153.down (by decide) (by decide))

private def F_n08r93 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (419, 3)]
private def I_n08r93 : List (ℕ × ℕ) := [(0, 1), (3, 842055478630692), (842055478630694, 842055478630695), (845316521399385, 845316521399386), (845316521399388, 1687372000030077), (1687372000030079, 1687372000030080)]
private def V_n08r93 : PLift (RootOK F_n08r93 I_n08r93 = true) := ⟨by decide +kernel⟩
private def c_n08w154 : PLift ((go 2 F_n08r93 (pp F_n08r93) (ps F_n08r93) 421 0 I_n08r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n92 : Ext F_n08r93 421 0 2 :=
  (runD V_n08r93.down c_n08w154.down (by decide) (by decide))

private def F_n08r94 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (421, 1)]
private def I_n08r94 : List (ℕ × ℕ) := [(0, 1), (3, 4819099926), (4819099928, 4819099929), (4837927815, 4837927816), (4837927818, 9657027741), (9657027743, 9657027744)]
private def V_n08r94 : PLift (RootOK F_n08r94 I_n08r94 = true) := ⟨by decide +kernel⟩
private def c_n08w155 : PLift ((go 2 F_n08r94 (pp F_n08r94) (ps F_n08r94) 423 0 I_n08r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n93 : Ext F_n08r94 423 0 2 :=
  (runD V_n08r94.down c_n08w155.down (by decide) (by decide))

private def F_n08r95 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (421, 2)]
private def I_n08r95 : List (ℕ × ℕ) := [(0, 1), (3, 2028863954058), (2028863954060, 2028863954061), (2036767610115, 2036767610116), (2036767610118, 4065631564173), (4065631564175, 4065631564176)]
private def V_n08r95 : PLift (RootOK F_n08r95 I_n08r95 = true) := ⟨by decide +kernel⟩
private def c_n08w156 : PLift ((go 2 F_n08r95 (pp F_n08r95) (ps F_n08r95) 423 0 I_n08r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n94 : Ext F_n08r95 423 0 2 :=
  (runD V_n08r95.down c_n08w156.down (by decide) (by decide))

private def F_n08r96 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (421, 3)]
private def I_n08r96 : List (ℕ × ℕ) := [(0, 1), (3, 854151747543630), (854151747543632, 854151747543633), (857479163858415, 857479163858416), (857479163858418, 1711630911402045), (1711630911402047, 1711630911402048)]
private def V_n08r96 : PLift (RootOK F_n08r96 I_n08r96 = true) := ⟨by decide +kernel⟩
private def c_n08w157 : PLift ((go 2 F_n08r96 (pp F_n08r96) (ps F_n08r96) 423 0 I_n08r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n95 : Ext F_n08r96 423 0 2 :=
  (runD V_n08r96.down c_n08w157.down (by decide) (by decide))

private def c_n08w158 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 423 431 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r97 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (431, 1)]
private def I_n08r97 : List (ℕ × ℕ) := [(0, 1), (3, 4933024296), (4933024298, 4933024299), (4952842965, 4952842966), (4952842968, 9885867261), (9885867263, 9885867264)]
private def V_n08r97 : PLift (RootOK F_n08r97 I_n08r97 = true) := ⟨by decide +kernel⟩
private def c_n08w159 : PLift ((go 2 F_n08r97 (pp F_n08r97) (ps F_n08r97) 433 0 I_n08r97 [[250, 207, 330, 189, 87, 27, 81, 21, 36, 10, 1, 0]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n96 : Ext F_n08r97 433 0 2 :=
  (runD V_n08r97.down c_n08w159.down (by decide) (by decide))

private def F_n08r98 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (431, 2)]
private def I_n08r98 : List (ℕ × ℕ) := [(0, 1), (3, 2126156356818), (2126156356820, 2126156356821), (2134675317915, 2134675317916), (2134675317918, 4260831674733), (4260831674735, 4260831674736)]
private def V_n08r98 : PLift (RootOK F_n08r98 I_n08r98 = true) := ⟨by decide +kernel⟩
private def c_n08w160 : PLift ((go 2 F_n08r98 (pp F_n08r98) (ps F_n08r98) 433 0 I_n08r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n97 : Ext F_n08r98 433 0 2 :=
  (runD V_n08r98.down c_n08w160.down (by decide) (by decide))

private def F_n08r99 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (431, 3)]
private def I_n08r99 : List (ℕ × ℕ) := [(0, 1), (3, 916373412673800), (916373412673802, 916373412673803), (920045062021365, 920045062021366), (920045062021368, 1836418474695165), (1836418474695167, 1836418474695168)]
private def V_n08r99 : PLift (RootOK F_n08r99 I_n08r99 = true) := ⟨by decide +kernel⟩
private def c_n08w161 : PLift ((go 2 F_n08r99 (pp F_n08r99) (ps F_n08r99) 433 0 I_n08r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n98 : Ext F_n08r99 433 0 2 :=
  (runD V_n08r99.down c_n08w161.down (by decide) (by decide))

private def F_n08r100 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (433, 1)]
private def I_n08r100 : List (ℕ × ℕ) := [(0, 1), (3, 4955809170), (4955809172, 4955809173), (4975825995, 4975825996), (4975825998, 9931635165), (9931635167, 9931635168)]
private def V_n08r100 : PLift (RootOK F_n08r100 I_n08r100 = true) := ⟨by decide +kernel⟩
private def c_n08w162 : PLift ((go 2 F_n08r100 (pp F_n08r100) (ps F_n08r100) 435 0 I_n08r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n99 : Ext F_n08r100 435 0 2 :=
  (runD V_n08r100.down c_n08w162.down (by decide) (by decide))

private def F_n08r101 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (433, 2)]
private def I_n08r101 : List (ℕ × ℕ) := [(0, 1), (3, 2145888255858), (2145888255860, 2145888255861), (2154532655835, 2154532655836), (2154532655838, 4300420911693), (4300420911695, 4300420911696)]
private def V_n08r101 : PLift (RootOK F_n08r101 I_n08r101 = true) := ⟨by decide +kernel⟩
private def c_n08w163 : PLift ((go 2 F_n08r101 (pp F_n08r101) (ps F_n08r101) 435 0 I_n08r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n100 : Ext F_n08r101 435 0 2 :=
  (runD V_n08r101.down c_n08w163.down (by decide) (by decide))

private def F_n08r102 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (433, 3)]
private def I_n08r102 : List (ℕ × ℕ) := [(0, 1), (3, 929169637671762), (929169637671764, 929169637671765), (932912639976555, 932912639976556), (932912639976558, 1862082277648317), (1862082277648319, 1862082277648320)]
private def V_n08r102 : PLift (RootOK F_n08r102 I_n08r102 = true) := ⟨by decide +kernel⟩
private def c_n08w164 : PLift ((go 2 F_n08r102 (pp F_n08r102) (ps F_n08r102) 435 0 I_n08r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n101 : Ext F_n08r102 435 0 2 :=
  (runD V_n08r102.down c_n08w164.down (by decide) (by decide))

private def c_n08w165 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 435 439 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r103 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (439, 1)]
private def I_n08r103 : List (ℕ × ℕ) := [(0, 1), (3, 5024163792), (5024163794, 5024163795), (5044775085, 5044775086), (5044775088, 10068938877), (10068938879, 10068938880)]
private def V_n08r103 : PLift (RootOK F_n08r103 I_n08r103 = true) := ⟨by decide +kernel⟩
private def c_n08w166 : PLift ((go 2 F_n08r103 (pp F_n08r103) (ps F_n08r103) 441 0 I_n08r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n102 : Ext F_n08r103 441 0 2 :=
  (runD V_n08r103.down c_n08w166.down (by decide) (by decide))

private def F_n08r104 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (439, 2)]
private def I_n08r104 : List (ℕ × ℕ) := [(0, 1), (3, 2205630789954), (2205630789956, 2205630789957), (2214656262315, 2214656262316), (2214656262318, 4420287052269), (4420287052271, 4420287052272)]
private def V_n08r104 : PLift (RootOK F_n08r104 I_n08r104 = true) := ⟨by decide +kernel⟩
private def c_n08w167 : PLift ((go 2 F_n08r104 (pp F_n08r104) (ps F_n08r104) 441 0 I_n08r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n103 : Ext F_n08r104 441 0 2 :=
  (runD V_n08r104.down c_n08w167.down (by decide) (by decide))

private def F_n08r105 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (439, 3)]
private def I_n08r105 : List (ℕ × ℕ) := [(0, 1), (3, 968271939675072), (968271939675074, 968271939675075), (972234099156285, 972234099156286), (972234099156288, 1940506038831357), (1940506038831359, 1940506038831360)]
private def V_n08r105 : PLift (RootOK F_n08r105 I_n08r105 = true) := ⟨by decide +kernel⟩
private def c_n08w168 : PLift ((go 2 F_n08r105 (pp F_n08r105) (ps F_n08r105) 441 0 I_n08r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n104 : Ext F_n08r105 441 0 2 :=
  (runD V_n08r105.down c_n08w168.down (by decide) (by decide))

private def c_n08w169 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 441 443 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r106 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (443, 1)]
private def I_n08r106 : List (ℕ × ℕ) := [(0, 1), (3, 5069733540), (5069733542, 5069733543), (5090741145, 5090741146), (5090741148, 10160474685), (10160474687, 10160474688)]
private def V_n08r106 : PLift (RootOK F_n08r106 I_n08r106 = true) := ⟨by decide +kernel⟩
private def c_n08w170 : PLift ((go 2 F_n08r106 (pp F_n08r106) (ps F_n08r106) 445 0 I_n08r106 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n105 : Ext F_n08r106 445 0 2 :=
  (runD V_n08r106.down c_n08w170.down (by decide) (by decide))

private def F_n08r107 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (443, 2)]
private def I_n08r107 : List (ℕ × ℕ) := [(0, 1), (3, 2245914843498), (2245914843500, 2245914843501), (2255198327235, 2255198327236), (2255198327238, 4501113170733), (4501113170735, 4501113170736)]
private def V_n08r107 : PLift (RootOK F_n08r107 I_n08r107 = true) := ⟨by decide +kernel⟩
private def c_n08w171 : PLift ((go 2 F_n08r107 (pp F_n08r107) (ps F_n08r107) 445 0 I_n08r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n106 : Ext F_n08r107 445 0 2 :=
  (runD V_n08r107.down c_n08w171.down (by decide) (by decide))

private def F_n08r108 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (443, 3)]
private def I_n08r108 : List (ℕ × ℕ) := [(0, 1), (3, 994940298554892), (994940298554894, 994940298554895), (999052858965105, 999052858965106), (999052858965108, 1993993157519997), (1993993157519999, 1993993157520000)]
private def V_n08r108 : PLift (RootOK F_n08r108 I_n08r108 = true) := ⟨by decide +kernel⟩
private def c_n08w172 : PLift ((go 2 F_n08r108 (pp F_n08r108) (ps F_n08r108) 445 0 I_n08r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n107 : Ext F_n08r108 445 0 2 :=
  (runD V_n08r108.down c_n08w172.down (by decide) (by decide))

private def c_n08w173 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 445 449 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r109 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (449, 1)]
private def I_n08r109 : List (ℕ × ℕ) := [(0, 1), (3, 5138088162), (5138088164, 5138088165), (5159690235, 5159690236), (5159690238, 10297778397), (10297778399, 10297778400)]
private def V_n08r109 : PLift (RootOK F_n08r109 I_n08r109 = true) := ⟨by decide +kernel⟩
private def c_n08w174 : PLift ((go 2 F_n08r109 (pp F_n08r109) (ps F_n08r109) 451 0 I_n08r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n108 : Ext F_n08r109 451 0 2 :=
  (runD V_n08r109.down c_n08w174.down (by decide) (by decide))

private def F_n08r110 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (449, 2)]
private def I_n08r110 : List (ℕ × ℕ) := [(0, 1), (3, 2307024470034), (2307024470036, 2307024470037), (2316700915515, 2316700915516), (2316700915518, 4623725385549), (4623725385551, 4623725385552)]
private def V_n08r110 : PLift (RootOK F_n08r110 I_n08r110 = true) := ⟨by decide +kernel⟩
private def c_n08w175 : PLift ((go 2 F_n08r110 (pp F_n08r110) (ps F_n08r110) 451 0 I_n08r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n109 : Ext F_n08r110 451 0 2 :=
  (runD V_n08r110.down c_n08w175.down (by decide) (by decide))

private def F_n08r111 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (449, 3)]
private def I_n08r111 : List (ℕ × ℕ) := [(0, 1), (3, 1035854009930562), (1035854009930564, 1035854009930565), (1040198711066235, 1040198711066236), (1040198711066238, 2076052720996797), (2076052720996799, 2076052720996800)]
private def V_n08r111 : PLift (RootOK F_n08r111 I_n08r111 = true) := ⟨by decide +kernel⟩
private def c_n08w176 : PLift ((go 2 F_n08r111 (pp F_n08r111) (ps F_n08r111) 451 0 I_n08r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n110 : Ext F_n08r111 451 0 2 :=
  (runD V_n08r111.down c_n08w176.down (by decide) (by decide))

private def c_n08w177 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 451 457 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r112 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (457, 1)]
private def I_n08r112 : List (ℕ × ℕ) := [(0, 1), (3, 5229227658), (5229227660, 5229227661), (5251622355, 5251622356), (5251622358, 10480850013), (10480850015, 10480850016)]
private def V_n08r112 : PLift (RootOK F_n08r112 I_n08r112 = true) := ⟨by decide +kernel⟩
private def c_n08w178 : PLift ((go 2 F_n08r112 (pp F_n08r112) (ps F_n08r112) 459 0 I_n08r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n111 : Ext F_n08r112 459 0 2 :=
  (runD V_n08r112.down c_n08w178.down (by decide) (by decide))

private def F_n08r113 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (457, 2)]
private def I_n08r113 : List (ℕ × ℕ) := [(0, 1), (3, 2389779925026), (2389779925028, 2389779925029), (2399991416235, 2399991416236), (2399991416238, 4789771341261), (4789771341263, 4789771341264)]
private def V_n08r113 : PLift (RootOK F_n08r113 I_n08r113 = true) := ⟨by decide +kernel⟩
private def c_n08w179 : PLift ((go 2 F_n08r113 (pp F_n08r113) (ps F_n08r113) 459 0 I_n08r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n112 : Ext F_n08r113 459 0 2 :=
  (runD V_n08r113.down c_n08w179.down (by decide) (by decide))

private def F_n08r114 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (457, 3)]
private def I_n08r114 : List (ℕ × ℕ) := [(0, 1), (3, 1092129448622202), (1092129448622204, 1092129448622205), (1096796077219395, 1096796077219396), (1096796077219398, 2188925525841597), (2188925525841599, 2188925525841600)]
private def V_n08r114 : PLift (RootOK F_n08r114 I_n08r114 = true) := ⟨by decide +kernel⟩
private def c_n08w180 : PLift ((go 2 F_n08r114 (pp F_n08r114) (ps F_n08r114) 459 0 I_n08r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n113 : Ext F_n08r114 459 0 2 :=
  (runD V_n08r114.down c_n08w180.down (by decide) (by decide))

private def c_n08w181 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 459 461 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r115 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (461, 1)]
private def I_n08r115 : List (ℕ × ℕ) := [(0, 1), (3, 5274797406), (5274797408, 5274797409), (5297588415, 5297588416), (5297588418, 10572385821), (10572385823, 10572385824)]
private def V_n08r115 : PLift (RootOK F_n08r115 I_n08r115 = true) := ⟨by decide +kernel⟩
private def c_n08w182 : PLift ((go 2 F_n08r115 (pp F_n08r115) (ps F_n08r115) 463 0 I_n08r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n114 : Ext F_n08r115 463 0 2 :=
  (runD V_n08r115.down c_n08w182.down (by decide) (by decide))

private def F_n08r116 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (461, 2)]
private def I_n08r116 : List (ℕ × ℕ) := [(0, 1), (3, 2431704489498), (2431704489500, 2431704489501), (2442188259315, 2442188259316), (2442188259318, 4873892748813), (4873892748815, 4873892748816)]
private def V_n08r116 : PLift (RootOK F_n08r116 I_n08r116 = true) := ⟨by decide +kernel⟩
private def c_n08w183 : PLift ((go 2 F_n08r116 (pp F_n08r116) (ps F_n08r116) 463 0 I_n08r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n115 : Ext F_n08r116 463 0 2 :=
  (runD V_n08r116.down c_n08w183.down (by decide) (by decide))

private def F_n08r117 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (461, 3)]
private def I_n08r117 : List (ℕ × ℕ) := [(0, 1), (3, 1121015792543910), (1121015792543912, 1121015792543913), (1125848787544215, 1125848787544216), (1125848787544218, 2246864580088125), (2246864580088127, 2246864580088128)]
private def V_n08r117 : PLift (RootOK F_n08r117 I_n08r117 = true) := ⟨by decide +kernel⟩
private def c_n08w184 : PLift ((go 2 F_n08r117 (pp F_n08r117) (ps F_n08r117) 463 0 I_n08r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n116 : Ext F_n08r117 463 0 2 :=
  (runD V_n08r117.down c_n08w184.down (by decide) (by decide))

private def F_n08r118 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (463, 1)]
private def I_n08r118 : List (ℕ × ℕ) := [(0, 1), (3, 5297582280), (5297582282, 5297582283), (5320571445, 5320571446), (5320571448, 10618153725), (10618153727, 10618153728)]
private def V_n08r118 : PLift (RootOK F_n08r118 I_n08r118 = true) := ⟨by decide +kernel⟩
private def c_n08w185 : PLift ((go 2 F_n08r118 (pp F_n08r118) (ps F_n08r118) 465 0 I_n08r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n117 : Ext F_n08r118 465 0 2 :=
  (runD V_n08r118.down c_n08w185.down (by decide) (by decide))

private def F_n08r119 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (463, 2)]
private def I_n08r119 : List (ℕ × ℕ) := [(0, 1), (3, 2452803480978), (2452803480980, 2452803480981), (2463424579035, 2463424579036), (2463424579038, 4916228060013), (4916228060015, 4916228060016)]
private def V_n08r119 : PLift (RootOK F_n08r119 I_n08r119 = true) := ⟨by decide +kernel⟩
private def c_n08w186 : PLift ((go 2 F_n08r119 (pp F_n08r119) (ps F_n08r119) 465 0 I_n08r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n118 : Ext F_n08r119 465 0 2 :=
  (runD V_n08r119.down c_n08w186.down (by decide) (by decide))

private def F_n08r120 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (463, 3)]
private def I_n08r120 : List (ℕ × ℕ) := [(0, 1), (3, 1135648034578152), (1135648034578154, 1135648034578155), (1140565580093205, 1140565580093206), (1140565580093208, 2276213614671357), (2276213614671359, 2276213614671360)]
private def V_n08r120 : PLift (RootOK F_n08r120 I_n08r120 = true) := ⟨by decide +kernel⟩
private def c_n08w187 : PLift ((go 2 F_n08r120 (pp F_n08r120) (ps F_n08r120) 465 0 I_n08r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n119 : Ext F_n08r120 465 0 2 :=
  (runD V_n08r120.down c_n08w187.down (by decide) (by decide))

private def c_n08w188 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 465 467 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r121 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (467, 1)]
private def I_n08r121 : List (ℕ × ℕ) := [(0, 1), (3, 5343152028), (5343152030, 5343152031), (5366537505, 5366537506), (5366537508, 10709689533), (10709689535, 10709689536)]
private def V_n08r121 : PLift (RootOK F_n08r121 I_n08r121 = true) := ⟨by decide +kernel⟩
private def c_n08w189 : PLift ((go 2 F_n08r121 (pp F_n08r121) (ps F_n08r121) 469 0 I_n08r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n120 : Ext F_n08r121 469 0 2 :=
  (runD V_n08r121.down c_n08w189.down (by decide) (by decide))

private def F_n08r122 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (467, 2)]
private def I_n08r122 : List (ℕ × ℕ) := [(0, 1), (3, 2495274882426), (2495274882428, 2495274882429), (2506173014835, 2506173014836), (2506173014838, 5001447897261), (5001447897263, 5001447897264)]
private def V_n08r122 : PLift (RootOK F_n08r122 I_n08r122 = true) := ⟨by decide +kernel⟩
private def c_n08w190 : PLift ((go 2 F_n08r122 (pp F_n08r122) (ps F_n08r122) 469 0 I_n08r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n121 : Ext F_n08r122 469 0 2 :=
  (runD V_n08r122.down c_n08w190.down (by decide) (by decide))

private def F_n08r123 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (467, 3)]
private def I_n08r123 : List (ℕ × ℕ) := [(0, 1), (3, 1165293392978292), (1165293392978294, 1165293392978295), (1170382797927945, 1170382797927946), (1170382797927948, 2335676190906237), (2335676190906239, 2335676190906240)]
private def V_n08r123 : PLift (RootOK F_n08r123 I_n08r123 = true) := ⟨by decide +kernel⟩
private def c_n08w191 : PLift ((go 2 F_n08r123 (pp F_n08r123) (ps F_n08r123) 469 0 I_n08r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n122 : Ext F_n08r123 469 0 2 :=
  (runD V_n08r123.down c_n08w191.down (by decide) (by decide))

private def c_n08w192 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 469 479 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r124 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (479, 1)]
private def I_n08r124 : List (ℕ × ℕ) := [(0, 1), (3, 5479861272), (5479861274, 5479861275), (5504435685, 5504435686), (5504435688, 10984296957), (10984296959, 10984296960)]
private def V_n08r124 : PLift (RootOK F_n08r124 I_n08r124 = true) := ⟨by decide +kernel⟩
private def c_n08w193 : PLift ((go 2 F_n08r124 (pp F_n08r124) (ps F_n08r124) 481 0 I_n08r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n123 : Ext F_n08r124 481 0 2 :=
  (runD V_n08r124.down c_n08w193.down (by decide) (by decide))

private def F_n08r125 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (479, 2)]
private def I_n08r125 : List (ℕ × ℕ) := [(0, 1), (3, 2624876434674), (2624876434676, 2624876434677), (2636624693115, 2636624693116), (2636624693118, 5261501127789), (5261501127791, 5261501127792)]
private def V_n08r125 : PLift (RootOK F_n08r125 I_n08r125 = true) := ⟨by decide +kernel⟩
private def c_n08w194 : PLift ((go 2 F_n08r125 (pp F_n08r125) (ps F_n08r125) 481 0 I_n08r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n124 : Ext F_n08r125 481 0 2 :=
  (runD V_n08r125.down c_n08w194.down (by decide) (by decide))

private def F_n08r126 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (479, 3)]
private def I_n08r126 : List (ℕ × ℕ) := [(0, 1), (3, 1257315835094232), (1257315835094234, 1257315835094235), (1262943228002085, 1262943228002086), (1262943228002088, 2520259063096317), (2520259063096319, 2520259063096320)]
private def V_n08r126 : PLift (RootOK F_n08r126 I_n08r126 = true) := ⟨by decide +kernel⟩
private def c_n08w195 : PLift ((go 2 F_n08r126 (pp F_n08r126) (ps F_n08r126) 481 0 I_n08r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n125 : Ext F_n08r126 481 0 2 :=
  (runD V_n08r126.down c_n08w195.down (by decide) (by decide))

private def c_n08w196 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 481 487 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r127 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (487, 1)]
private def I_n08r127 : List (ℕ × ℕ) := [(0, 1), (3, 5571000768), (5571000770, 5571000771), (5596367805, 5596367806), (5596367808, 11167368573), (11167368575, 11167368576)]
private def V_n08r127 : PLift (RootOK F_n08r127 I_n08r127 = true) := ⟨by decide +kernel⟩
private def c_n08w197 : PLift ((go 2 F_n08r127 (pp F_n08r127) (ps F_n08r127) 489 0 I_n08r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n126 : Ext F_n08r127 489 0 2 :=
  (runD V_n08r127.down c_n08w197.down (by decide) (by decide))

private def F_n08r128 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (487, 2)]
private def I_n08r128 : List (ℕ × ℕ) := [(0, 1), (3, 2713100259426), (2713100259428, 2713100259429), (2725431121035, 2725431121036), (2725431121038, 5438531380461), (5438531380463, 5438531380464)]
private def V_n08r128 : PLift (RootOK F_n08r128 I_n08r128 = true) := ⟨by decide +kernel⟩
private def c_n08w198 : PLift ((go 2 F_n08r128 (pp F_n08r128) (ps F_n08r128) 489 0 I_n08r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n127 : Ext F_n08r128 489 0 2 :=
  (runD V_n08r128.down c_n08w198.down (by decide) (by decide))

private def F_n08r129 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (487, 3)]
private def I_n08r129 : List (ℕ × ℕ) := [(0, 1), (3, 1321279849225872), (1321279849225874, 1321279849225875), (1327284955944045, 1327284955944046), (1327284955944048, 2648564805169917), (2648564805169919, 2648564805169920)]
private def V_n08r129 : PLift (RootOK F_n08r129 I_n08r129 = true) := ⟨by decide +kernel⟩
private def c_n08w199 : PLift ((go 2 F_n08r129 (pp F_n08r129) (ps F_n08r129) 489 0 I_n08r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n128 : Ext F_n08r129 489 0 2 :=
  (runD V_n08r129.down c_n08w199.down (by decide) (by decide))

private def c_n08w200 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 489 491 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r130 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (491, 1)]
private def I_n08r130 : List (ℕ × ℕ) := [(0, 1), (3, 5616570516), (5616570518, 5616570519), (5642333865, 5642333866), (5642333868, 11258904381), (11258904383, 11258904384)]
private def V_n08r130 : PLift (RootOK F_n08r130 I_n08r130 = true) := ⟨by decide +kernel⟩
private def c_n08w201 : PLift ((go 2 F_n08r130 (pp F_n08r130) (ps F_n08r130) 493 0 I_n08r130 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n129 : Ext F_n08r130 493 0 2 :=
  (runD V_n08r130.down c_n08w201.down (by decide) (by decide))

private def F_n08r131 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (491, 2)]
private def I_n08r131 : List (ℕ × ℕ) := [(0, 1), (3, 2757759008778), (2757759008780, 2757759008781), (2770385927715, 2770385927716), (2770385927718, 5528144936493), (5528144936495, 5528144936496)]
private def V_n08r131 : PLift (RootOK F_n08r131 I_n08r131 = true) := ⟨by decide +kernel⟩
private def c_n08w202 : PLift ((go 2 F_n08r131 (pp F_n08r131) (ps F_n08r131) 493 0 I_n08r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n130 : Ext F_n08r131 493 0 2 :=
  (runD V_n08r131.down c_n08w202.down (by decide) (by decide))

private def F_n08r132 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (491, 3)]
private def I_n08r132 : List (ℕ × ℕ) := [(0, 1), (3, 1354059696195420), (1354059696195422, 1354059696195423), (1360259490508065, 1360259490508066), (1360259490508068, 2714319186703485), (2714319186703487, 2714319186703488)]
private def V_n08r132 : PLift (RootOK F_n08r132 I_n08r132 = true) := ⟨by decide +kernel⟩
private def c_n08w203 : PLift ((go 2 F_n08r132 (pp F_n08r132) (ps F_n08r132) 493 0 I_n08r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n131 : Ext F_n08r132 493 0 2 :=
  (runD V_n08r132.down c_n08w203.down (by decide) (by decide))

private def c_n08w204 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 493 499 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r133 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (499, 1)]
private def I_n08r133 : List (ℕ × ℕ) := [(0, 1), (3, 5707710012), (5707710014, 5707710015), (5734265985, 5734265986), (5734265988, 11441975997), (11441975999, 11441976000)]
private def V_n08r133 : PLift (RootOK F_n08r133 I_n08r133 = true) := ⟨by decide +kernel⟩
private def c_n08w205 : PLift ((go 2 F_n08r133 (pp F_n08r133) (ps F_n08r133) 501 0 I_n08r133 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n132 : Ext F_n08r133 501 0 2 :=
  (runD V_n08r133.down c_n08w205.down (by decide) (by decide))

private def F_n08r134 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (499, 2)]
private def I_n08r134 : List (ℕ × ℕ) := [(0, 1), (3, 2848170181434), (2848170181436, 2848170181437), (2861398726515, 2861398726516), (2861398726518, 5709568907949), (5709568907951, 5709568907952)]
private def V_n08r134 : PLift (RootOK F_n08r134 I_n08r134 = true) := ⟨by decide +kernel⟩
private def c_n08w206 : PLift ((go 2 F_n08r134 (pp F_n08r134) (ps F_n08r134) 501 0 I_n08r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n133 : Ext F_n08r134 501 0 2 :=
  (runD V_n08r134.down c_n08w206.down (by decide) (by decide))

private def F_n08r135 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (499, 3)]
private def I_n08r135 : List (ℕ × ℕ) := [(0, 1), (3, 1421236943421012), (1421236943421014, 1421236943421015), (1427837964530985, 1427837964530986), (1427837964530988, 2849074907951997), (2849074907951999, 2849074907952000)]
private def V_n08r135 : PLift (RootOK F_n08r135 I_n08r135 = true) := ⟨by decide +kernel⟩
private def c_n08w207 : PLift ((go 2 F_n08r135 (pp F_n08r135) (ps F_n08r135) 501 0 I_n08r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n134 : Ext F_n08r135 501 0 2 :=
  (runD V_n08r135.down c_n08w207.down (by decide) (by decide))

private def c_n08w208 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 501 503 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r136 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (503, 1)]
private def I_n08r136 : List (ℕ × ℕ) := [(0, 1), (3, 5753279760), (5753279762, 5753279763), (5780232045, 5780232046), (5780232048, 11533511805), (11533511807, 11533511808)]
private def V_n08r136 : PLift (RootOK F_n08r136 I_n08r136 = true) := ⟨by decide +kernel⟩
private def c_n08w209 : PLift ((go 2 F_n08r136 (pp F_n08r136) (ps F_n08r136) 505 0 I_n08r136 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n135 : Ext F_n08r136 505 0 2 :=
  (runD V_n08r136.down c_n08w209.down (by decide) (by decide))

private def F_n08r137 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (503, 2)]
private def I_n08r137 : List (ℕ × ℕ) := [(0, 1), (3, 2893922604738), (2893922604740, 2893922604741), (2907456718635, 2907456718636), (2907456718638, 5801379323373), (5801379323375, 5801379323376)]
private def V_n08r137 : PLift (RootOK F_n08r137 I_n08r137 = true) := ⟨by decide +kernel⟩
private def c_n08w210 : PLift ((go 2 F_n08r137 (pp F_n08r137) (ps F_n08r137) 505 0 I_n08r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n136 : Ext F_n08r137 505 0 2 :=
  (runD V_n08r137.down c_n08w210.down (by decide) (by decide))

private def F_n08r138 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (503, 3)]
private def I_n08r138 : List (ℕ × ℕ) := [(0, 1), (3, 1455643093068672), (1455643093068674, 1455643093068675), (1462450729473405, 1462450729473406), (1462450729473408, 2918093822542077), (2918093822542079, 2918093822542080)]
private def V_n08r138 : PLift (RootOK F_n08r138 I_n08r138 = true) := ⟨by decide +kernel⟩
private def c_n08w211 : PLift ((go 2 F_n08r138 (pp F_n08r138) (ps F_n08r138) 505 0 I_n08r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n137 : Ext F_n08r138 505 0 2 :=
  (runD V_n08r138.down c_n08w211.down (by decide) (by decide))

private def c_n08w212 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 505 509 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r139 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (509, 1)]
private def I_n08r139 : List (ℕ × ℕ) := [(0, 1), (3, 5821634382), (5821634384, 5821634385), (5849181135, 5849181136), (5849181138, 11670815517), (11670815519, 11670815520)]
private def V_n08r139 : PLift (RootOK F_n08r139 I_n08r139 = true) := ⟨by decide +kernel⟩
private def c_n08w213 : PLift ((go 2 F_n08r139 (pp F_n08r139) (ps F_n08r139) 511 0 I_n08r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n138 : Ext F_n08r139 511 0 2 :=
  (runD V_n08r139.down c_n08w213.down (by decide) (by decide))

private def F_n08r140 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (509, 2)]
private def I_n08r140 : List (ℕ × ℕ) := [(0, 1), (3, 2963234785914), (2963234785916, 2963234785917), (2977233197715, 2977233197716), (2977233197718, 5940467983629), (5940467983631, 5940467983632)]
private def V_n08r140 : PLift (RootOK F_n08r140 I_n08r140 = true) := ⟨by decide +kernel⟩
private def c_n08w214 : PLift ((go 2 F_n08r140 (pp F_n08r140) (ps F_n08r140) 511 0 I_n08r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n139 : Ext F_n08r140 511 0 2 :=
  (runD V_n08r140.down c_n08w214.down (by decide) (by decide))

private def F_n08r141 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (509, 3)]
private def I_n08r141 : List (ℕ × ℕ) := [(0, 1), (3, 1508286528915702), (1508286528915704, 1508286528915705), (1515411697636935, 1515411697636936), (1515411697636938, 3023698226552637), (3023698226552639, 3023698226552640)]
private def V_n08r141 : PLift (RootOK F_n08r141 I_n08r141 = true) := ⟨by decide +kernel⟩
private def c_n08w215 : PLift ((go 2 F_n08r141 (pp F_n08r141) (ps F_n08r141) 511 0 I_n08r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n140 : Ext F_n08r141 511 0 2 :=
  (runD V_n08r141.down c_n08w215.down (by decide) (by decide))

private def c_n08w216 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 511 521 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r142 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (521, 1)]
private def I_n08r142 : List (ℕ × ℕ) := [(0, 1), (3, 5958343626), (5958343628, 5958343629), (5987079315, 5987079316), (5987079318, 11945422941), (11945422943, 11945422944)]
private def V_n08r142 : PLift (RootOK F_n08r142 I_n08r142 = true) := ⟨by decide +kernel⟩
private def c_n08w217 : PLift ((go 2 F_n08r142 (pp F_n08r142) (ps F_n08r142) 523 0 I_n08r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n141 : Ext F_n08r142 523 0 2 :=
  (runD V_n08r142.down c_n08w217.down (by decide) (by decide))

private def F_n08r143 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (521, 2)]
private def I_n08r143 : List (ℕ × ℕ) := [(0, 1), (3, 3104319914658), (3104319914660, 3104319914661), (3119268323115, 3119268323116), (3119268323118, 6223588237773), (6223588237775, 6223588237776)]
private def V_n08r143 : PLift (RootOK F_n08r143 I_n08r143 = true) := ⟨by decide +kernel⟩
private def c_n08w218 : PLift ((go 2 F_n08r143 (pp F_n08r143) (ps F_n08r143) 523 0 I_n08r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n142 : Ext F_n08r143 523 0 2 :=
  (runD V_n08r143.down c_n08w218.down (by decide) (by decide))

private def F_n08r144 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (521, 3)]
private def I_n08r144 : List (ℕ × ℕ) := [(0, 1), (3, 1617350698422330), (1617350698422332, 1617350698422333), (1625138796342915, 1625138796342916), (1625138796342918, 3242489494765245), (3242489494765247, 3242489494765248)]
private def V_n08r144 : PLift (RootOK F_n08r144 I_n08r144 = true) := ⟨by decide +kernel⟩
private def c_n08w219 : PLift ((go 2 F_n08r144 (pp F_n08r144) (ps F_n08r144) 523 0 I_n08r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n143 : Ext F_n08r144 523 0 2 :=
  (runD V_n08r144.down c_n08w219.down (by decide) (by decide))

private def F_n08r145 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (523, 1)]
private def I_n08r145 : List (ℕ × ℕ) := [(0, 1), (3, 5981128500), (5981128502, 5981128503), (6010062345, 6010062346), (6010062348, 11991190845), (11991190847, 11991190848)]
private def V_n08r145 : PLift (RootOK F_n08r145 I_n08r145 = true) := ⟨by decide +kernel⟩
private def c_n08w220 : PLift ((go 2 F_n08r145 (pp F_n08r145) (ps F_n08r145) 525 0 I_n08r145 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n144 : Ext F_n08r145 525 0 2 :=
  (runD V_n08r145.down c_n08w220.down (by decide) (by decide))

private def F_n08r146 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (523, 2)]
private def I_n08r146 : List (ℕ × ℕ) := [(0, 1), (3, 3128153091018), (3128153091020, 3128153091021), (3143262606435, 3143262606436), (3143262606438, 6271415697453), (6271415697455, 6271415697456)]
private def V_n08r146 : PLift (RootOK F_n08r146 I_n08r146 = true) := ⟨by decide +kernel⟩
private def c_n08w221 : PLift ((go 2 F_n08r146 (pp F_n08r146) (ps F_n08r146) 525 0 I_n08r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n145 : Ext F_n08r146 525 0 2 :=
  (runD V_n08r146.down c_n08w221.down (by decide) (by decide))

private def F_n08r147 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (523, 3)]
private def I_n08r147 : List (ℕ × ℕ) := [(0, 1), (3, 1636024089487932), (1636024089487934, 1636024089487935), (1643926343165505, 1643926343165506), (1643926343165508, 3279950432653437), (3279950432653439, 3279950432653440)]
private def V_n08r147 : PLift (RootOK F_n08r147 I_n08r147 = true) := ⟨by decide +kernel⟩
private def c_n08w222 : PLift ((go 2 F_n08r147 (pp F_n08r147) (ps F_n08r147) 525 0 I_n08r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n146 : Ext F_n08r147 525 0 2 :=
  (runD V_n08r147.down c_n08w222.down (by decide) (by decide))

private def c_n08w223 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 525 541 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r148 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (541, 1)]
private def I_n08r148 : List (ℕ × ℕ) := [(0, 1), (3, 6186192366), (6186192368, 6186192369), (6216909615, 6216909616), (6216909618, 12403101981), (12403101983, 12403101984)]
private def V_n08r148 : PLift (RootOK F_n08r148 I_n08r148 = true) := ⟨by decide +kernel⟩
private def c_n08w224 : PLift ((go 2 F_n08r148 (pp F_n08r148) (ps F_n08r148) 543 0 I_n08r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n147 : Ext F_n08r148 543 0 2 :=
  (runD V_n08r148.down c_n08w224.down (by decide) (by decide))

private def F_n08r149 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (541, 2)]
private def I_n08r149 : List (ℕ × ℕ) := [(0, 1), (3, 3346752955578), (3346752955580, 3346752955581), (3363348101715, 3363348101716), (3363348101718, 6710101057293), (6710101057295, 6710101057296)]
private def V_n08r149 : PLift (RootOK F_n08r149 I_n08r149 = true) := ⟨by decide +kernel⟩
private def c_n08w225 : PLift ((go 2 F_n08r149 (pp F_n08r149) (ps F_n08r149) 543 0 I_n08r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n148 : Ext F_n08r149 543 0 2 :=
  (runD V_n08r149.down c_n08w225.down (by decide) (by decide))

private def F_n08r150 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (541, 3)]
private def I_n08r150 : List (ℕ × ℕ) := [(0, 1), (3, 1810593371853270), (1810593371853272, 1810593371853273), (1819571323027815, 1819571323027816), (1819571323027818, 3630164694881085), (3630164694881087, 3630164694881088)]
private def V_n08r150 : PLift (RootOK F_n08r150 I_n08r150 = true) := ⟨by decide +kernel⟩
private def c_n08w226 : PLift ((go 2 F_n08r150 (pp F_n08r150) (ps F_n08r150) 543 0 I_n08r150 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n149 : Ext F_n08r150 543 0 2 :=
  (runD V_n08r150.down c_n08w226.down (by decide) (by decide))

private def c_n08w227 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 543 547 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r151 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (547, 1)]
private def I_n08r151 : List (ℕ × ℕ) := [(0, 1), (3, 6254546988), (6254546990, 6254546991), (6285858705, 6285858706), (6285858708, 12540405693), (12540405695, 12540405696)]
private def V_n08r151 : PLift (RootOK F_n08r151 I_n08r151 = true) := ⟨by decide +kernel⟩
private def c_n08w228 : PLift ((go 2 F_n08r151 (pp F_n08r151) (ps F_n08r151) 549 0 I_n08r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n150 : Ext F_n08r151 549 0 2 :=
  (runD V_n08r151.down c_n08w228.down (by decide) (by decide))

private def F_n08r152 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (547, 2)]
private def I_n08r152 : List (ℕ × ℕ) := [(0, 1), (3, 3421260088026), (3421260088028, 3421260088029), (3438364711635, 3438364711636), (3438364711638, 6859624799661), (6859624799663, 6859624799664)]
private def V_n08r152 : PLift (RootOK F_n08r152 I_n08r152 = true) := ⟨by decide +kernel⟩
private def c_n08w229 : PLift ((go 2 F_n08r152 (pp F_n08r152) (ps F_n08r152) 549 0 I_n08r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n151 : Ext F_n08r152 549 0 2 :=
  (runD V_n08r152.down c_n08w229.down (by decide) (by decide))

private def F_n08r153 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 2), (547, 3)]
private def I_n08r153 : List (ℕ × ℕ) := [(0, 1), (3, 1871429291035812), (1871429291035814, 1871429291035815), (1880785497264345, 1880785497264346), (1880785497264348, 3752214788300157), (3752214788300159, 3752214788300160)]
private def V_n08r153 : PLift (RootOK F_n08r153 I_n08r153 = true) := ⟨by decide +kernel⟩
private def c_n08w230 : PLift ((go 2 F_n08r153 (pp F_n08r153) (ps F_n08r153) 549 0 I_n08r153 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n152 : Ext F_n08r153 549 0 2 :=
  (runD V_n08r153.down c_n08w230.down (by decide) (by decide))

private def c_n08w231 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 549 563 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w232 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 563 569 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w233 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 569 571 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w234 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 571 577 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w235 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 577 587 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w236 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 587 593 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w237 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 593 599 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w238 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 599 601 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w239 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 601 613 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w240 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 613 619 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w241 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 619 643 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w242 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 643 673 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w243 : PLift ((go 3 F_n08r0 (pp F_n08r0) (ps F_n08r0) 673 0 I_n08r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n153 : Ext F_n08r0 193 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n08r0.down c_n08w0.down (by decide) (by decide)) (ext_split (ext_peel (p := 233) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n0, n08n1, n08n2]) (by decide)) (runD V_n08r0.down c_n08w17.down (by decide) (by decide)))) (ext_split (ext_peel (p := 239) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n3, n08n4, n08n5]) (by decide)) (ext_split (ext_peel (p := 241) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n6, n08n7, n08n8]) (by decide)) (runD V_n08r0.down c_n08w37.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 251) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n9, n08n10, n08n11]) (by decide)) (ext_split (runD V_n08r0.down c_n08w44.down (by decide) (by decide)) (ext_peel (p := 257) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n12, n08n13, n08n14]) (by decide)))) (ext_split (ext_split (runD V_n08r0.down c_n08w50.down (by decide) (by decide)) (ext_peel (p := 263) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n15, n08n16, n08n17]) (by decide))) (ext_split (runD V_n08r0.down c_n08w56.down (by decide) (by decide)) (ext_peel (p := 269) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n18, n08n19, n08n20]) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 271) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n21, n08n22, n08n23]) (by decide)) (ext_split (runD V_n08r0.down c_n08w65.down (by decide) (by decide)) (ext_peel (p := 277) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n24, n08n25, n08n26]) (by decide)))) (ext_split (runD V_n08r0.down c_n08w70.down (by decide) (by decide)) (ext_split (ext_peel (p := 281) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n27, n08n28, n08n29]) (by decide)) (ext_peel (p := 283) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n30, n08n31, n08n32]) (by decide))))) (ext_split (ext_split (runD V_n08r0.down c_n08w77.down (by decide) (by decide)) (ext_split (ext_peel (p := 293) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n33, n08n34, n08n35]) (by decide)) (runD V_n08r0.down c_n08w81.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 307) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n36, n08n37, n08n38]) (by decide)) (runD V_n08r0.down c_n08w85.down (by decide) (by decide))) (ext_split (ext_peel (p := 311) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n39, n08n40, n08n41]) (by decide)) (ext_peel (p := 313) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n42, n08n43, n08n44]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n08r0.down c_n08w92.down (by decide) (by decide)) (ext_split (ext_peel (p := 317) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n45, n08n46, n08n47]) (by decide)) (runD V_n08r0.down c_n08w96.down (by decide) (by decide)))) (ext_split (ext_peel (p := 331) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n48, n08n49, n08n50]) (by decide)) (ext_split (runD V_n08r0.down c_n08w100.down (by decide) (by decide)) (ext_peel (p := 337) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n51, n08n52, n08n53]) (by decide))))) (ext_split (ext_split (runD V_n08r0.down c_n08w104.down (by decide) (by decide)) (ext_split (ext_peel (p := 347) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n54, n08n55, n08n56]) (by decide)) (ext_peel (p := 349) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n57, n08n58, n08n59]) (by decide)))) (ext_split (ext_split (runD V_n08r0.down c_n08w111.down (by decide) (by decide)) (ext_peel (p := 353) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n60, n08n61, n08n62]) (by decide))) (ext_split (runD V_n08r0.down c_n08w115.down (by decide) (by decide)) (ext_peel (p := 359) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n63, n08n64, n08n65]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n08r0.down c_n08w119.down (by decide) (by decide)) (ext_split (ext_peel (p := 367) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n66, n08n67, n08n68]) (by decide)) (runD V_n08r0.down c_n08w123.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 373) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n69, n08n70, n08n71]) (by decide)) (runD V_n08r0.down c_n08w127.down (by decide) (by decide))) (ext_split (ext_peel (p := 379) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n72, n08n73, n08n74]) (by decide)) (runD V_n08r0.down c_n08w131.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 383) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n75, n08n76, n08n77]) (by decide)) (ext_split (runD V_n08r0.down c_n08w135.down (by decide) (by decide)) (ext_peel (p := 389) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n78, n08n79, n08n80]) (by decide)))) (ext_split (ext_split (runD V_n08r0.down c_n08w139.down (by decide) (by decide)) (ext_peel (p := 397) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n81, n08n82, n08n83]) (by decide))) (ext_split (runD V_n08r0.down c_n08w143.down (by decide) (by decide)) (ext_peel (p := 401) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n84, n08n85, n08n86]) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n08r0.down c_n08w147.down (by decide) (by decide)) (ext_split (ext_peel (p := 409) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n87, n08n88, n08n89]) (by decide)) (runD V_n08r0.down c_n08w151.down (by decide) (by decide)))) (ext_split (ext_peel (p := 419) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n90, n08n91, n08n92]) (by decide)) (ext_split (ext_peel (p := 421) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n93, n08n94, n08n95]) (by decide)) (runD V_n08r0.down c_n08w158.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 431) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n96, n08n97, n08n98]) (by decide)) (ext_split (ext_peel (p := 433) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n99, n08n100, n08n101]) (by decide)) (runD V_n08r0.down c_n08w165.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 439) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n102, n08n103, n08n104]) (by decide)) (runD V_n08r0.down c_n08w169.down (by decide) (by decide))) (ext_split (ext_peel (p := 443) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n105, n08n106, n08n107]) (by decide)) (runD V_n08r0.down c_n08w173.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 449) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n108, n08n109, n08n110]) (by decide)) (ext_split (runD V_n08r0.down c_n08w177.down (by decide) (by decide)) (ext_peel (p := 457) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n111, n08n112, n08n113]) (by decide)))) (ext_split (runD V_n08r0.down c_n08w181.down (by decide) (by decide)) (ext_split (ext_peel (p := 461) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n114, n08n115, n08n116]) (by decide)) (ext_peel (p := 463) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n117, n08n118, n08n119]) (by decide))))) (ext_split (ext_split (runD V_n08r0.down c_n08w188.down (by decide) (by decide)) (ext_split (ext_peel (p := 467) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n120, n08n121, n08n122]) (by decide)) (runD V_n08r0.down c_n08w192.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 479) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n123, n08n124, n08n125]) (by decide)) (runD V_n08r0.down c_n08w196.down (by decide) (by decide))) (ext_split (ext_peel (p := 487) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n126, n08n127, n08n128]) (by decide)) (runD V_n08r0.down c_n08w200.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 491) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n129, n08n130, n08n131]) (by decide)) (ext_split (runD V_n08r0.down c_n08w204.down (by decide) (by decide)) (ext_peel (p := 499) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n132, n08n133, n08n134]) (by decide)))) (ext_split (runD V_n08r0.down c_n08w208.down (by decide) (by decide)) (ext_split (ext_peel (p := 503) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n135, n08n136, n08n137]) (by decide)) (runD V_n08r0.down c_n08w212.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 509) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n138, n08n139, n08n140]) (by decide)) (ext_split (runD V_n08r0.down c_n08w216.down (by decide) (by decide)) (ext_peel (p := 521) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n141, n08n142, n08n143]) (by decide)))) (ext_split (ext_split (ext_peel (p := 523) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n144, n08n145, n08n146]) (by decide)) (runD V_n08r0.down c_n08w223.down (by decide) (by decide))) (ext_split (ext_peel (p := 541) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n147, n08n148, n08n149]) (by decide)) (runD V_n08r0.down c_n08w227.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 547) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n150, n08n151, n08n152]) (by decide)) (ext_split (runD V_n08r0.down c_n08w231.down (by decide) (by decide)) (runD V_n08r0.down c_n08w232.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n08r0.down c_n08w233.down (by decide) (by decide)) (runD V_n08r0.down c_n08w234.down (by decide) (by decide))) (ext_split (runD V_n08r0.down c_n08w235.down (by decide) (by decide)) (runD V_n08r0.down c_n08w236.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n08r0.down c_n08w237.down (by decide) (by decide)) (ext_split (runD V_n08r0.down c_n08w238.down (by decide) (by decide)) (runD V_n08r0.down c_n08w239.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n08r0.down c_n08w240.down (by decide) (by decide)) (runD V_n08r0.down c_n08w241.down (by decide) (by decide))) (ext_split (runD V_n08r0.down c_n08w242.down (by decide) (by decide)) (runD V_n08r0.down c_n08w243.down (by decide) (by decide)))))))))

private def F_n08r154 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3)]
private def I_n08r154 : List (ℕ × ℕ) := [(0, 1), (3, 2386760622), (2386760624, 2386760625), (2408292495, 2408292496), (2408292498, 4795053117), (4795053119, 4795053120)]
private def V_n08r154 : PLift (RootOK F_n08r154 I_n08r154 = true) := ⟨by decide +kernel⟩
private def c_n08w244 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 199 227 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r155 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (227, 1)]
private def I_n08r155 : List (ℕ × ℕ) := [(0, 1), (3, 546589714992), (546589714994, 546589714995), (546682396365, 546682396366), (546682396368, 1093272111357), (1093272111359, 1093272111360)]
private def V_n08r155 : PLift (RootOK F_n08r155 I_n08r155 = true) := ⟨by decide +kernel⟩
private def c_n08w245 : PLift ((go 2 F_n08r155 (pp F_n08r155) (ps F_n08r155) 229 13775 I_n08r155 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w246 : PLift ((go 2 F_n08r155 (pp F_n08r155) (ps F_n08r155) 13775 15697 I_n08r155 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w247 : PLift ((go 2 F_n08r155 (pp F_n08r155) (ps F_n08r155) 15697 17633 I_n08r155 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w248 : PLift ((go 2 F_n08r155 (pp F_n08r155) (ps F_n08r155) 17633 19571 I_n08r155 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w249 : PLift ((go 2 F_n08r155 (pp F_n08r155) (ps F_n08r155) 19571 21503 I_n08r155 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w250 : PLift ((go 2 F_n08r155 (pp F_n08r155) (ps F_n08r155) 21503 23421 I_n08r155 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w251 : PLift ((go 2 F_n08r155 (pp F_n08r155) (ps F_n08r155) 23421 0 I_n08r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n154 : Ext F_n08r155 229 0 2 :=
  (ext_split (ext_split (runD V_n08r155.down c_n08w245.down (by decide) (by decide)) (ext_split (runD V_n08r155.down c_n08w246.down (by decide) (by decide)) (runD V_n08r155.down c_n08w247.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n08r155.down c_n08w248.down (by decide) (by decide)) (runD V_n08r155.down c_n08w249.down (by decide) (by decide))) (ext_split (runD V_n08r155.down c_n08w250.down (by decide) (by decide)) (runD V_n08r155.down c_n08w251.down (by decide) (by decide)))))

private def F_n08r156 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (227, 2)]
private def I_n08r156 : List (ℕ × ℕ) := [(0, 1), (3, 124080660356982), (124080660356984, 124080660356985), (124096903974855, 124096903974856), (124096903974858, 248177564331837), (248177564331839, 248177564331840)]
private def V_n08r156 : PLift (RootOK F_n08r156 I_n08r156 = true) := ⟨by decide +kernel⟩
private def c_n08w252 : PLift ((go 2 F_n08r156 (pp F_n08r156) (ps F_n08r156) 229 0 I_n08r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n155 : Ext F_n08r156 229 0 2 :=
  (runD V_n08r156.down c_n08w252.down (by decide) (by decide))

private def F_n08r157 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (229, 1)]
private def I_n08r157 : List (ℕ × ℕ) := [(0, 1), (3, 551363236242), (551363236244, 551363236245), (551498981355, 551498981356), (551498981358, 1102862217597), (1102862217599, 1102862217600)]
private def V_n08r157 : PLift (RootOK F_n08r157 I_n08r157 = true) := ⟨by decide +kernel⟩
private def c_n08w253 : PLift ((go 2 F_n08r157 (pp F_n08r157) (ps F_n08r157) 231 10037 I_n08r157 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w254 : PLift ((go 2 F_n08r157 (pp F_n08r157) (ps F_n08r157) 10037 11929 I_n08r157 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w255 : PLift ((go 2 F_n08r157 (pp F_n08r157) (ps F_n08r157) 11929 13813 I_n08r157 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w256 : PLift ((go 2 F_n08r157 (pp F_n08r157) (ps F_n08r157) 13813 15711 I_n08r157 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w257 : PLift ((go 2 F_n08r157 (pp F_n08r157) (ps F_n08r157) 15711 0 I_n08r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n156 : Ext F_n08r157 231 0 2 :=
  (ext_split (ext_split (runD V_n08r157.down c_n08w253.down (by decide) (by decide)) (runD V_n08r157.down c_n08w254.down (by decide) (by decide))) (ext_split (runD V_n08r157.down c_n08w255.down (by decide) (by decide)) (ext_split (runD V_n08r157.down c_n08w256.down (by decide) (by decide)) (runD V_n08r157.down c_n08w257.down (by decide) (by decide)))))

private def F_n08r158 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (229, 2)]
private def I_n08r158 : List (ℕ × ℕ) := [(0, 1), (3, 126266976153222), (126266976153224, 126266976153225), (126293266730295, 126293266730296), (126293266730298, 252560242883517), (252560242883519, 252560242883520)]
private def V_n08r158 : PLift (RootOK F_n08r158 I_n08r158 = true) := ⟨by decide +kernel⟩
private def c_n08w258 : PLift ((go 2 F_n08r158 (pp F_n08r158) (ps F_n08r158) 231 0 I_n08r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n157 : Ext F_n08r158 231 0 2 :=
  (runD V_n08r158.down c_n08w258.down (by decide) (by decide))

private def c_n08w259 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 231 233 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r159 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (233, 1)]
private def I_n08r159 : List (ℕ × ℕ) := [(0, 1), (3, 560910278742), (560910278744, 560910278745), (561132151335, 561132151336), (561132151338, 1122042430077), (1122042430079, 1122042430080)]
private def V_n08r159 : PLift (RootOK F_n08r159 I_n08r159 = true) := ⟨by decide +kernel⟩
private def c_n08w260 : PLift ((go 2 F_n08r159 (pp F_n08r159) (ps F_n08r159) 235 6899 I_n08r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w261 : PLift ((go 2 F_n08r159 (pp F_n08r159) (ps F_n08r159) 6899 8741 I_n08r159 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w262 : PLift ((go 2 F_n08r159 (pp F_n08r159) (ps F_n08r159) 8741 0 I_n08r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n158 : Ext F_n08r159 235 0 2 :=
  (ext_split (runD V_n08r159.down c_n08w260.down (by decide) (by decide)) (ext_split (runD V_n08r159.down c_n08w261.down (by decide) (by decide)) (runD V_n08r159.down c_n08w262.down (by decide) (by decide))))

private def F_n08r160 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (233, 2)]
private def I_n08r160 : List (ℕ × ℕ) := [(0, 1), (3, 130696890000702), (130696890000704, 130696890000705), (130743791261055, 130743791261056), (130743791261058, 261440681261757), (261440681261759, 261440681261760)]
private def V_n08r160 : PLift (RootOK F_n08r160 I_n08r160 = true) := ⟨by decide +kernel⟩
private def c_n08w263 : PLift ((go 2 F_n08r160 (pp F_n08r160) (ps F_n08r160) 235 0 I_n08r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n159 : Ext F_n08r160 235 0 2 :=
  (runD V_n08r160.down c_n08w263.down (by decide) (by decide))

private def c_n08w264 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 235 239 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r161 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (239, 1)]
private def I_n08r161 : List (ℕ × ℕ) := [(0, 1), (3, 575230842492), (575230842494, 575230842495), (575581906305, 575581906306), (575581906308, 1150812748797), (1150812748799, 1150812748800)]
private def V_n08r161 : PLift (RootOK F_n08r161 I_n08r161 = true) := ⟨by decide +kernel⟩
private def c_n08w265 : PLift ((go 2 F_n08r161 (pp F_n08r161) (ps F_n08r161) 241 5099 I_n08r161 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w266 : PLift ((go 2 F_n08r161 (pp F_n08r161) (ps F_n08r161) 5099 0 I_n08r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n160 : Ext F_n08r161 241 0 2 :=
  (ext_split (runD V_n08r161.down c_n08w265.down (by decide) (by decide)) (runD V_n08r161.down c_n08w266.down (by decide) (by decide)))

private def F_n08r162 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (239, 2)]
private def I_n08r162 : List (ℕ × ℕ) := [(0, 1), (3, 137484966409422), (137484966409424, 137484966409425), (137564075606895, 137564075606896), (137564075606898, 275049042016317), (275049042016319, 275049042016320)]
private def V_n08r162 : PLift (RootOK F_n08r162 I_n08r162 = true) := ⟨by decide +kernel⟩
private def c_n08w267 : PLift ((go 2 F_n08r162 (pp F_n08r162) (ps F_n08r162) 241 0 I_n08r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n161 : Ext F_n08r162 241 0 2 :=
  (runD V_n08r162.down c_n08w267.down (by decide) (by decide))

private def F_n08r163 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (241, 1)]
private def I_n08r163 : List (ℕ × ℕ) := [(0, 1), (3, 580004363742), (580004363744, 580004363745), (580398491295, 580398491296), (580398491298, 1160402855037), (1160402855039, 1160402855040)]
private def V_n08r163 : PLift (RootOK F_n08r163 I_n08r163 = true) := ⟨by decide +kernel⟩
private def c_n08w268 : PLift ((go 2 F_n08r163 (pp F_n08r163) (ps F_n08r163) 243 4755 I_n08r163 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w269 : PLift ((go 2 F_n08r163 (pp F_n08r163) (ps F_n08r163) 4755 0 I_n08r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n162 : Ext F_n08r163 243 0 2 :=
  (ext_split (runD V_n08r163.down c_n08w268.down (by decide) (by decide)) (runD V_n08r163.down c_n08w269.down (by decide) (by decide)))

private def F_n08r164 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (241, 2)]
private def I_n08r164 : List (ℕ × ℕ) := [(0, 1), (3, 139785846715662), (139785846715664, 139785846715665), (139876036402095, 139876036402096), (139876036402098, 279661883117757), (279661883117759, 279661883117760)]
private def V_n08r164 : PLift (RootOK F_n08r164 I_n08r164 = true) := ⟨by decide +kernel⟩
private def c_n08w270 : PLift ((go 2 F_n08r164 (pp F_n08r164) (ps F_n08r164) 243 0 I_n08r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n163 : Ext F_n08r164 243 0 2 :=
  (runD V_n08r164.down c_n08w270.down (by decide) (by decide))

private def c_n08w271 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 243 251 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r165 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (251, 1)]
private def I_n08r165 : List (ℕ × ℕ) := [(0, 1), (3, 603871969992), (603871969994, 603871969995), (604481416245, 604481416246), (604481416248, 1208353386237), (1208353386239, 1208353386240)]
private def V_n08r165 : PLift (RootOK F_n08r165 I_n08r165 = true) := ⟨by decide +kernel⟩
private def c_n08w272 : PLift ((go 2 F_n08r165 (pp F_n08r165) (ps F_n08r165) 253 3741 I_n08r165 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w273 : PLift ((go 2 F_n08r165 (pp F_n08r165) (ps F_n08r165) 3741 0 I_n08r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n164 : Ext F_n08r165 253 0 2 :=
  (ext_split (runD V_n08r165.down c_n08w272.down (by decide) (by decide)) (runD V_n08r165.down c_n08w273.down (by decide) (by decide)))

private def F_n08r166 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (251, 2)]
private def I_n08r166 : List (ℕ × ℕ) := [(0, 1), (3, 151576659521862), (151576659521864, 151576659521865), (151724835477495, 151724835477496), (151724835477498, 303301494999357), (303301494999359, 303301494999360)]
private def V_n08r166 : PLift (RootOK F_n08r166 I_n08r166 = true) := ⟨by decide +kernel⟩
private def c_n08w274 : PLift ((go 2 F_n08r166 (pp F_n08r166) (ps F_n08r166) 253 0 I_n08r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n165 : Ext F_n08r166 253 0 2 :=
  (runD V_n08r166.down c_n08w274.down (by decide) (by decide))

private def c_n08w275 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 253 257 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r167 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (257, 1)]
private def I_n08r167 : List (ℕ × ℕ) := [(0, 1), (3, 618192533742), (618192533744, 618192533745), (618931171215, 618931171216), (618931171218, 1237123704957), (1237123704959, 1237123704960)]
private def V_n08r167 : PLift (RootOK F_n08r167 I_n08r167 = true) := ⟨by decide +kernel⟩
private def c_n08w276 : PLift ((go 2 F_n08r167 (pp F_n08r167) (ps F_n08r167) 259 0 I_n08r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n166 : Ext F_n08r167 259 0 2 :=
  (runD V_n08r167.down c_n08w276.down (by decide) (by decide))

private def F_n08r168 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (257, 2)]
private def I_n08r168 : List (ℕ × ℕ) := [(0, 1), (3, 158880276225582), (158880276225584, 158880276225585), (159065311002255, 159065311002256), (159065311002258, 317945587227837), (317945587227839, 317945587227840)]
private def V_n08r168 : PLift (RootOK F_n08r168 I_n08r168 = true) := ⟨by decide +kernel⟩
private def c_n08w277 : PLift ((go 2 F_n08r168 (pp F_n08r168) (ps F_n08r168) 259 0 I_n08r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n167 : Ext F_n08r168 259 0 2 :=
  (runD V_n08r168.down c_n08w277.down (by decide) (by decide))

private def c_n08w278 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 259 263 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r169 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (263, 1)]
private def I_n08r169 : List (ℕ × ℕ) := [(0, 1), (3, 632513097492), (632513097494, 632513097495), (633380926185, 633380926186), (633380926188, 1265894023677), (1265894023679, 1265894023680)]
private def V_n08r169 : PLift (RootOK F_n08r169 I_n08r169 = true) := ⟨by decide +kernel⟩
private def c_n08w279 : PLift ((go 2 F_n08r169 (pp F_n08r169) (ps F_n08r169) 265 0 I_n08r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n168 : Ext F_n08r169 265 0 2 :=
  (runD V_n08r169.down c_n08w279.down (by decide) (by decide))

private def F_n08r170 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (263, 2)]
private def I_n08r170 : List (ℕ × ℕ) := [(0, 1), (3, 166355739694302), (166355739694304, 166355739694305), (166579183586655, 166579183586656), (166579183586658, 332934923280957), (332934923280959, 332934923280960)]
private def V_n08r170 : PLift (RootOK F_n08r170 I_n08r170 = true) := ⟨by decide +kernel⟩
private def c_n08w280 : PLift ((go 2 F_n08r170 (pp F_n08r170) (ps F_n08r170) 265 0 I_n08r170 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n169 : Ext F_n08r170 265 0 2 :=
  (runD V_n08r170.down c_n08w280.down (by decide) (by decide))

private def c_n08w281 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 265 269 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r171 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (269, 1)]
private def I_n08r171 : List (ℕ × ℕ) := [(0, 1), (3, 646833661242), (646833661244, 646833661245), (647830681155, 647830681156), (647830681158, 1294664342397), (1294664342399, 1294664342400)]
private def V_n08r171 : PLift (RootOK F_n08r171 I_n08r171 = true) := ⟨by decide +kernel⟩
private def c_n08w282 : PLift ((go 2 F_n08r171 (pp F_n08r171) (ps F_n08r171) 271 0 I_n08r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n170 : Ext F_n08r171 271 0 2 :=
  (runD V_n08r171.down c_n08w282.down (by decide) (by decide))

private def F_n08r172 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (269, 2)]
private def I_n08r172 : List (ℕ × ℕ) := [(0, 1), (3, 174003049928022), (174003049928024, 174003049928025), (174266453230695, 174266453230696), (174266453230698, 348269503158717), (348269503158719, 348269503158720)]
private def V_n08r172 : PLift (RootOK F_n08r172 I_n08r172 = true) := ⟨by decide +kernel⟩
private def c_n08w283 : PLift ((go 2 F_n08r172 (pp F_n08r172) (ps F_n08r172) 271 0 I_n08r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n171 : Ext F_n08r172 271 0 2 :=
  (runD V_n08r172.down c_n08w283.down (by decide) (by decide))

private def F_n08r173 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (271, 1)]
private def I_n08r173 : List (ℕ × ℕ) := [(0, 1), (3, 651607182492), (651607182494, 651607182495), (652647266145, 652647266146), (652647266148, 1304254448637), (1304254448639, 1304254448640)]
private def V_n08r173 : PLift (RootOK F_n08r173 I_n08r173 = true) := ⟨by decide +kernel⟩
private def c_n08w284 : PLift ((go 2 F_n08r173 (pp F_n08r173) (ps F_n08r173) 273 0 I_n08r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n172 : Ext F_n08r173 273 0 2 :=
  (runD V_n08r173.down c_n08w284.down (by decide) (by decide))

private def F_n08r174 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (271, 2)]
private def I_n08r174 : List (ℕ × ℕ) := [(0, 1), (3, 176590341509262), (176590341509264, 176590341509265), (176867409125295, 176867409125296), (176867409125298, 353457750634557), (353457750634559, 353457750634560)]
private def V_n08r174 : PLift (RootOK F_n08r174 I_n08r174 = true) := ⟨by decide +kernel⟩
private def c_n08w285 : PLift ((go 2 F_n08r174 (pp F_n08r174) (ps F_n08r174) 273 0 I_n08r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n173 : Ext F_n08r174 273 0 2 :=
  (runD V_n08r174.down c_n08w285.down (by decide) (by decide))

private def c_n08w286 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 273 277 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r175 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (277, 1)]
private def I_n08r175 : List (ℕ × ℕ) := [(0, 1), (3, 665927746242), (665927746244, 665927746245), (667097021115, 667097021116), (667097021118, 1333024767357), (1333024767359, 1333024767360)]
private def V_n08r175 : PLift (RootOK F_n08r175 I_n08r175 = true) := ⟨by decide +kernel⟩
private def c_n08w287 : PLift ((go 2 F_n08r175 (pp F_n08r175) (ps F_n08r175) 279 0 I_n08r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n174 : Ext F_n08r175 279 0 2 :=
  (runD V_n08r175.down c_n08w287.down (by decide) (by decide))

private def F_n08r176 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (277, 2)]
private def I_n08r176 : List (ℕ × ℕ) := [(0, 1), (3, 184466780762982), (184466780762984, 184466780762985), (184785874848855, 184785874848856), (184785874848858, 369252655611837), (369252655611839, 369252655611840)]
private def V_n08r176 : PLift (RootOK F_n08r176 I_n08r176 = true) := ⟨by decide +kernel⟩
private def c_n08w288 : PLift ((go 2 F_n08r176 (pp F_n08r176) (ps F_n08r176) 279 0 I_n08r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n175 : Ext F_n08r176 279 0 2 :=
  (runD V_n08r176.down c_n08w288.down (by decide) (by decide))

private def c_n08w289 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 279 281 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r177 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (281, 1)]
private def I_n08r177 : List (ℕ × ℕ) := [(0, 1), (3, 675474788742), (675474788744, 675474788745), (676730191095, 676730191096), (676730191098, 1352204979837), (1352204979839, 1352204979840)]
private def V_n08r177 : PLift (RootOK F_n08r177 I_n08r177 = true) := ⟨by decide +kernel⟩
private def c_n08w290 : PLift ((go 2 F_n08r177 (pp F_n08r177) (ps F_n08r177) 283 0 I_n08r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n176 : Ext F_n08r177 283 0 2 :=
  (runD V_n08r177.down c_n08w290.down (by decide) (by decide))

private def F_n08r178 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (281, 2)]
private def I_n08r178 : List (ℕ × ℕ) := [(0, 1), (3, 189813210690462), (189813210690464, 189813210690465), (190161183697695, 190161183697696), (190161183697698, 379974394388157), (379974394388159, 379974394388160)]
private def V_n08r178 : PLift (RootOK F_n08r178 I_n08r178 = true) := ⟨by decide +kernel⟩
private def c_n08w291 : PLift ((go 2 F_n08r178 (pp F_n08r178) (ps F_n08r178) 283 0 I_n08r178 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n177 : Ext F_n08r178 283 0 2 :=
  (runD V_n08r178.down c_n08w291.down (by decide) (by decide))

private def F_n08r179 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (283, 1)]
private def I_n08r179 : List (ℕ × ℕ) := [(0, 1), (3, 680248309992), (680248309994, 680248309995), (681546776085, 681546776086), (681546776088, 1361795086077), (1361795086079, 1361795086080)]
private def V_n08r179 : PLift (RootOK F_n08r179 I_n08r179 = true) := ⟨by decide +kernel⟩
private def c_n08w292 : PLift ((go 2 F_n08r179 (pp F_n08r179) (ps F_n08r179) 285 0 I_n08r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n178 : Ext F_n08r179 285 0 2 :=
  (runD V_n08r179.down c_n08w292.down (by decide) (by decide))

private def F_n08r180 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (283, 2)]
private def I_n08r180 : List (ℕ × ℕ) := [(0, 1), (3, 192515066781702), (192515066781704, 192515066781705), (192877737632055, 192877737632056), (192877737632058, 385392804413757), (385392804413759, 385392804413760)]
private def V_n08r180 : PLift (RootOK F_n08r180 I_n08r180 = true) := ⟨by decide +kernel⟩
private def c_n08w293 : PLift ((go 2 F_n08r180 (pp F_n08r180) (ps F_n08r180) 285 0 I_n08r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n179 : Ext F_n08r180 285 0 2 :=
  (runD V_n08r180.down c_n08w293.down (by decide) (by decide))

private def c_n08w294 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 285 293 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r181 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (293, 1)]
private def I_n08r181 : List (ℕ × ℕ) := [(0, 1), (3, 704115916242), (704115916244, 704115916245), (705629701035, 705629701036), (705629701038, 1409745617277), (1409745617279, 1409745617280)]
private def V_n08r181 : PLift (RootOK F_n08r181 I_n08r181 = true) := ⟨by decide +kernel⟩
private def c_n08w295 : PLift ((go 2 F_n08r181 (pp F_n08r181) (ps F_n08r181) 295 0 I_n08r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n180 : Ext F_n08r181 295 0 2 :=
  (runD V_n08r181.down c_n08w295.down (by decide) (by decide))

private def F_n08r182 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (293, 2)]
private def I_n08r182 : List (ℕ × ℕ) := [(0, 1), (3, 206310758512902), (206310758512904, 206310758512905), (206749502403255, 206749502403256), (206749502403258, 413060260916157), (413060260916159, 413060260916160)]
private def V_n08r182 : PLift (RootOK F_n08r182 I_n08r182 = true) := ⟨by decide +kernel⟩
private def c_n08w296 : PLift ((go 2 F_n08r182 (pp F_n08r182) (ps F_n08r182) 295 0 I_n08r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n181 : Ext F_n08r182 295 0 2 :=
  (runD V_n08r182.down c_n08w296.down (by decide) (by decide))

private def c_n08w297 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 295 307 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r183 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (307, 1)]
private def I_n08r183 : List (ℕ × ℕ) := [(0, 1), (3, 737530564992), (737530564994, 737530564995), (739345795965, 739345795966), (739345795968, 1476876360957), (1476876360959, 1476876360960)]
private def V_n08r183 : PLift (RootOK F_n08r183 I_n08r183 = true) := ⟨by decide +kernel⟩
private def c_n08w298 : PLift ((go 2 F_n08r183 (pp F_n08r183) (ps F_n08r183) 309 0 I_n08r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n182 : Ext F_n08r183 309 0 2 :=
  (runD V_n08r183.down c_n08w298.down (by decide) (by decide))

private def F_n08r184 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (307, 2)]
private def I_n08r184 : List (ℕ × ℕ) := [(0, 1), (3, 226426678506582), (226426678506584, 226426678506585), (226979159361255, 226979159361256), (226979159361258, 453405837867837), (453405837867839, 453405837867840)]
private def V_n08r184 : PLift (RootOK F_n08r184 I_n08r184 = true) := ⟨by decide +kernel⟩
private def c_n08w299 : PLift ((go 2 F_n08r184 (pp F_n08r184) (ps F_n08r184) 309 0 I_n08r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n183 : Ext F_n08r184 309 0 2 :=
  (runD V_n08r184.down c_n08w299.down (by decide) (by decide))

private def c_n08w300 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 309 311 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r185 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (311, 1)]
private def I_n08r185 : List (ℕ × ℕ) := [(0, 1), (3, 747077607492), (747077607494, 747077607495), (748978965945, 748978965946), (748978965948, 1496056573437), (1496056573439, 1496056573440)]
private def V_n08r185 : PLift (RootOK F_n08r185 I_n08r185 = true) := ⟨by decide +kernel⟩
private def c_n08w301 : PLift ((go 2 F_n08r185 (pp F_n08r185) (ps F_n08r185) 313 0 I_n08r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n184 : Ext F_n08r185 313 0 2 :=
  (runD V_n08r185.down c_n08w301.down (by decide) (by decide))

private def F_n08r186 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (311, 2)]
private def I_n08r186 : List (ℕ × ℕ) := [(0, 1), (3, 232345930984062), (232345930984064, 232345930984065), (232932458408895, 232932458408896), (232932458408898, 465278389392957), (465278389392959, 465278389392960)]
private def V_n08r186 : PLift (RootOK F_n08r186 I_n08r186 = true) := ⟨by decide +kernel⟩
private def c_n08w302 : PLift ((go 2 F_n08r186 (pp F_n08r186) (ps F_n08r186) 313 0 I_n08r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n185 : Ext F_n08r186 313 0 2 :=
  (runD V_n08r186.down c_n08w302.down (by decide) (by decide))

private def F_n08r187 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (313, 1)]
private def I_n08r187 : List (ℕ × ℕ) := [(0, 1), (3, 751851128742), (751851128744, 751851128745), (753795550935, 753795550936), (753795550938, 1505646679677), (1505646679679, 1505646679680)]
private def V_n08r187 : PLift (RootOK F_n08r187 I_n08r187 = true) := ⟨by decide +kernel⟩
private def c_n08w303 : PLift ((go 2 F_n08r187 (pp F_n08r187) (ps F_n08r187) 315 0 I_n08r187 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n186 : Ext F_n08r187 315 0 2 :=
  (runD V_n08r187.down c_n08w303.down (by decide) (by decide))

private def F_n08r188 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (313, 2)]
private def I_n08r188 : List (ℕ × ℕ) := [(0, 1), (3, 235334198350302), (235334198350304, 235334198350305), (235938007442655, 235938007442656), (235938007442658, 471272205792957), (471272205792959, 471272205792960)]
private def V_n08r188 : PLift (RootOK F_n08r188 I_n08r188 = true) := ⟨by decide +kernel⟩
private def c_n08w304 : PLift ((go 2 F_n08r188 (pp F_n08r188) (ps F_n08r188) 315 0 I_n08r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n187 : Ext F_n08r188 315 0 2 :=
  (runD V_n08r188.down c_n08w304.down (by decide) (by decide))

private def c_n08w305 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 315 317 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r189 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (317, 1)]
private def I_n08r189 : List (ℕ × ℕ) := [(0, 1), (3, 761398171242), (761398171244, 761398171245), (763428720915, 763428720916), (763428720918, 1524826892157), (1524826892159, 1524826892160)]
private def V_n08r189 : PLift (RootOK F_n08r189 I_n08r189 = true) := ⟨by decide +kernel⟩
private def c_n08w306 : PLift ((go 2 F_n08r189 (pp F_n08r189) (ps F_n08r189) 319 0 I_n08r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n188 : Ext F_n08r189 319 0 2 :=
  (runD V_n08r189.down c_n08w306.down (by decide) (by decide))

private def F_n08r190 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (317, 2)]
private def I_n08r190 : List (ℕ × ℕ) := [(0, 1), (3, 241368015337782), (241368015337784, 241368015337785), (242006904530055, 242006904530056), (242006904530058, 483374919867837), (483374919867839, 483374919867840)]
private def V_n08r190 : PLift (RootOK F_n08r190 I_n08r190 = true) := ⟨by decide +kernel⟩
private def c_n08w307 : PLift ((go 2 F_n08r190 (pp F_n08r190) (ps F_n08r190) 319 0 I_n08r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n189 : Ext F_n08r190 319 0 2 :=
  (runD V_n08r190.down c_n08w307.down (by decide) (by decide))

private def c_n08w308 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 319 331 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r191 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (331, 1)]
private def I_n08r191 : List (ℕ × ℕ) := [(0, 1), (3, 794812819992), (794812819994, 794812819995), (797144815845, 797144815846), (797144815848, 1591957635837), (1591957635839, 1591957635840)]
private def V_n08r191 : PLift (RootOK F_n08r191 I_n08r191 = true) := ⟨by decide +kernel⟩
private def c_n08w309 : PLift ((go 2 F_n08r191 (pp F_n08r191) (ps F_n08r191) 333 0 I_n08r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n190 : Ext F_n08r191 333 0 2 :=
  (runD V_n08r191.down c_n08w309.down (by decide) (by decide))

private def F_n08r192 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (331, 2)]
private def I_n08r192 : List (ℕ × ℕ) := [(0, 1), (3, 263087838471462), (263087838471464, 263087838471465), (263854934044695, 263854934044696), (263854934044698, 526942772516157), (526942772516159, 526942772516160)]
private def V_n08r192 : PLift (RootOK F_n08r192 I_n08r192 = true) := ⟨by decide +kernel⟩
private def c_n08w310 : PLift ((go 2 F_n08r192 (pp F_n08r192) (ps F_n08r192) 333 0 I_n08r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n191 : Ext F_n08r192 333 0 2 :=
  (runD V_n08r192.down c_n08w310.down (by decide) (by decide))

private def c_n08w311 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 333 337 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r193 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (337, 1)]
private def I_n08r193 : List (ℕ × ℕ) := [(0, 1), (3, 809133383742), (809133383744, 809133383745), (811594570815, 811594570816), (811594570818, 1620727954557), (1620727954559, 1620727954560)]
private def V_n08r193 : PLift (RootOK F_n08r193 I_n08r193 = true) := ⟨by decide +kernel⟩
private def c_n08w312 : PLift ((go 2 F_n08r193 (pp F_n08r193) (ps F_n08r193) 339 0 I_n08r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n192 : Ext F_n08r193 339 0 2 :=
  (runD V_n08r193.down c_n08w312.down (by decide) (by decide))

private def F_n08r194 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (337, 2)]
private def I_n08r194 : List (ℕ × ℕ) := [(0, 1), (3, 272682745375182), (272682745375184, 272682745375185), (273507370364655, 273507370364656), (273507370364658, 546190115739837), (546190115739839, 546190115739840)]
private def V_n08r194 : PLift (RootOK F_n08r194 I_n08r194 = true) := ⟨by decide +kernel⟩
private def c_n08w313 : PLift ((go 2 F_n08r194 (pp F_n08r194) (ps F_n08r194) 339 0 I_n08r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n193 : Ext F_n08r194 339 0 2 :=
  (runD V_n08r194.down c_n08w313.down (by decide) (by decide))

private def c_n08w314 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 339 347 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r195 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (347, 1)]
private def I_n08r195 : List (ℕ × ℕ) := [(0, 1), (3, 833000989992), (833000989994, 833000989995), (835677495765, 835677495766), (835677495768, 1668678485757), (1668678485759, 1668678485760)]
private def V_n08r195 : PLift (RootOK F_n08r195 I_n08r195 = true) := ⟨by decide +kernel⟩
private def c_n08w315 : PLift ((go 2 F_n08r195 (pp F_n08r195) (ps F_n08r195) 349 0 I_n08r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n194 : Ext F_n08r195 349 0 2 :=
  (runD V_n08r195.down c_n08w315.down (by decide) (by decide))

private def F_n08r196 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (347, 2)]
private def I_n08r196 : List (ℕ × ℕ) := [(0, 1), (3, 289056138581382), (289056138581384, 289056138581385), (289980091030455, 289980091030456), (289980091030458, 579036229611837), (579036229611839, 579036229611840)]
private def V_n08r196 : PLift (RootOK F_n08r196 I_n08r196 = true) := ⟨by decide +kernel⟩
private def c_n08w316 : PLift ((go 2 F_n08r196 (pp F_n08r196) (ps F_n08r196) 349 0 I_n08r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n195 : Ext F_n08r196 349 0 2 :=
  (runD V_n08r196.down c_n08w316.down (by decide) (by decide))

private def F_n08r197 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (349, 1)]
private def I_n08r197 : List (ℕ × ℕ) := [(0, 1), (3, 837774511242), (837774511244, 837774511245), (840494080755, 840494080756), (840494080758, 1678268591997), (1678268591999, 1678268592000)]
private def V_n08r197 : PLift (RootOK F_n08r197 I_n08r197 = true) := ⟨by decide +kernel⟩
private def c_n08w317 : PLift ((go 2 F_n08r197 (pp F_n08r197) (ps F_n08r197) 351 0 I_n08r197 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n196 : Ext F_n08r197 351 0 2 :=
  (runD V_n08r197.down c_n08w317.down (by decide) (by decide))

private def F_n08r198 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (349, 2)]
private def I_n08r198 : List (ℕ × ℕ) := [(0, 1), (3, 292388099477622), (292388099477624, 292388099477625), (293332434183495, 293332434183496), (293332434183498, 585720533661117), (585720533661119, 585720533661120)]
private def V_n08r198 : PLift (RootOK F_n08r198 I_n08r198 = true) := ⟨by decide +kernel⟩
private def c_n08w318 : PLift ((go 2 F_n08r198 (pp F_n08r198) (ps F_n08r198) 351 0 I_n08r198 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n197 : Ext F_n08r198 351 0 2 :=
  (runD V_n08r198.down c_n08w318.down (by decide) (by decide))

private def c_n08w319 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 351 353 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r199 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (353, 1)]
private def I_n08r199 : List (ℕ × ℕ) := [(0, 1), (3, 847321553742), (847321553744, 847321553745), (850127250735, 850127250736), (850127250738, 1697448804477), (1697448804479, 1697448804480)]
private def V_n08r199 : PLift (RootOK F_n08r199 I_n08r199 = true) := ⟨by decide +kernel⟩
private def c_n08w320 : PLift ((go 2 F_n08r199 (pp F_n08r199) (ps F_n08r199) 355 0 I_n08r199 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n198 : Ext F_n08r199 355 0 2 :=
  (runD V_n08r199.down c_n08w320.down (by decide) (by decide))

private def F_n08r200 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (353, 2)]
private def I_n08r200 : List (ℕ × ℕ) := [(0, 1), (3, 299109303525102), (299109303525104, 299109303525105), (300094919509455, 300094919509456), (300094919509458, 599204223034557), (599204223034559, 599204223034560)]
private def V_n08r200 : PLift (RootOK F_n08r200 I_n08r200 = true) := ⟨by decide +kernel⟩
private def c_n08w321 : PLift ((go 2 F_n08r200 (pp F_n08r200) (ps F_n08r200) 355 0 I_n08r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n199 : Ext F_n08r200 355 0 2 :=
  (runD V_n08r200.down c_n08w321.down (by decide) (by decide))

private def c_n08w322 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 355 359 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r201 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (359, 1)]
private def I_n08r201 : List (ℕ × ℕ) := [(0, 1), (3, 861642117492), (861642117494, 861642117495), (864577005705, 864577005706), (864577005708, 1726219123197), (1726219123199, 1726219123200)]
private def V_n08r201 : PLift (RootOK F_n08r201 I_n08r201 = true) := ⟨by decide +kernel⟩
private def c_n08w323 : PLift ((go 2 F_n08r201 (pp F_n08r201) (ps F_n08r201) 361 0 I_n08r201 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n200 : Ext F_n08r201 361 0 2 :=
  (runD V_n08r201.down c_n08w323.down (by decide) (by decide))

private def F_n08r202 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (359, 2)]
private def I_n08r202 : List (ℕ × ℕ) := [(0, 1), (3, 309334315233822), (309334315233824, 309334315233825), (310383145048095, 310383145048096), (310383145048098, 619717460281917), (619717460281919, 619717460281920)]
private def V_n08r202 : PLift (RootOK F_n08r202 I_n08r202 = true) := ⟨by decide +kernel⟩
private def c_n08w324 : PLift ((go 2 F_n08r202 (pp F_n08r202) (ps F_n08r202) 361 0 I_n08r202 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n201 : Ext F_n08r202 361 0 2 :=
  (runD V_n08r202.down c_n08w324.down (by decide) (by decide))

private def c_n08w325 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 361 367 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r203 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (367, 1)]
private def I_n08r203 : List (ℕ × ℕ) := [(0, 1), (3, 880736202492), (880736202494, 880736202495), (883843345665, 883843345666), (883843345668, 1764579548157), (1764579548159, 1764579548160)]
private def V_n08r203 : PLift (RootOK F_n08r203 I_n08r203 = true) := ⟨by decide +kernel⟩
private def c_n08w326 : PLift ((go 2 F_n08r203 (pp F_n08r203) (ps F_n08r203) 369 0 I_n08r203 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n202 : Ext F_n08r203 369 0 2 :=
  (runD V_n08r203.down c_n08w326.down (by decide) (by decide))

private def F_n08r204 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (367, 2)]
private def I_n08r204 : List (ℕ × ℕ) := [(0, 1), (3, 323234981368782), (323234981368784, 323234981368785), (324370507859055, 324370507859056), (324370507859058, 647605489227837), (647605489227839, 647605489227840)]
private def V_n08r204 : PLift (RootOK F_n08r204 I_n08r204 = true) := ⟨by decide +kernel⟩
private def c_n08w327 : PLift ((go 2 F_n08r204 (pp F_n08r204) (ps F_n08r204) 369 0 I_n08r204 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n203 : Ext F_n08r204 369 0 2 :=
  (runD V_n08r204.down c_n08w327.down (by decide) (by decide))

private def c_n08w328 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 369 373 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r205 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (373, 1)]
private def I_n08r205 : List (ℕ × ℕ) := [(0, 1), (3, 895056766242), (895056766244, 895056766245), (898293100635, 898293100636), (898293100638, 1793349866877), (1793349866879, 1793349866880)]
private def V_n08r205 : PLift (RootOK F_n08r205 I_n08r205 = true) := ⟨by decide +kernel⟩
private def c_n08w329 : PLift ((go 2 F_n08r205 (pp F_n08r205) (ps F_n08r205) 375 0 I_n08r205 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n204 : Ext F_n08r205 375 0 2 :=
  (runD V_n08r205.down c_n08w329.down (by decide) (by decide))

private def F_n08r206 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (373, 2)]
private def I_n08r206 : List (ℕ × ℕ) := [(0, 1), (3, 333860968862502), (333860968862504, 333860968862505), (335063326536855, 335063326536856), (335063326536858, 668924295399357), (668924295399359, 668924295399360)]
private def V_n08r206 : PLift (RootOK F_n08r206 I_n08r206 = true) := ⟨by decide +kernel⟩
private def c_n08w330 : PLift ((go 2 F_n08r206 (pp F_n08r206) (ps F_n08r206) 375 0 I_n08r206 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n205 : Ext F_n08r206 375 0 2 :=
  (runD V_n08r206.down c_n08w330.down (by decide) (by decide))

private def c_n08w331 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 375 379 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r207 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (379, 1)]
private def I_n08r207 : List (ℕ × ℕ) := [(0, 1), (3, 909377329992), (909377329994, 909377329995), (912742855605, 912742855606), (912742855608, 1822120185597), (1822120185599, 1822120185600)]
private def V_n08r207 : PLift (RootOK F_n08r207 I_n08r207 = true) := ⟨by decide +kernel⟩
private def c_n08w332 : PLift ((go 2 F_n08r207 (pp F_n08r207) (ps F_n08r207) 381 0 I_n08r207 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n206 : Ext F_n08r207 381 0 2 :=
  (runD V_n08r207.down c_n08w332.down (by decide) (by decide))

private def F_n08r208 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (379, 2)]
private def I_n08r208 : List (ℕ × ℕ) := [(0, 1), (3, 344658803121222), (344658803121224, 344658803121225), (345929542274295, 345929542274296), (345929542274298, 690588345395517), (690588345395519, 690588345395520)]
private def V_n08r208 : PLift (RootOK F_n08r208 I_n08r208 = true) := ⟨by decide +kernel⟩
private def c_n08w333 : PLift ((go 2 F_n08r208 (pp F_n08r208) (ps F_n08r208) 381 0 I_n08r208 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n207 : Ext F_n08r208 381 0 2 :=
  (runD V_n08r208.down c_n08w333.down (by decide) (by decide))

private def c_n08w334 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 381 383 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r209 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (383, 1)]
private def I_n08r209 : List (ℕ × ℕ) := [(0, 1), (3, 918924372492), (918924372494, 918924372495), (922376025585, 922376025586), (922376025588, 1841300398077), (1841300398079, 1841300398080)]
private def V_n08r209 : PLift (RootOK F_n08r209 I_n08r209 = true) := ⟨by decide +kernel⟩
private def c_n08w335 : PLift ((go 2 F_n08r209 (pp F_n08r209) (ps F_n08r209) 385 0 I_n08r209 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n208 : Ext F_n08r209 385 0 2 :=
  (runD V_n08r209.down c_n08w335.down (by decide) (by decide))

private def F_n08r210 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (383, 2)]
private def I_n08r210 : List (ℕ × ℕ) := [(0, 1), (3, 351952829718702), (351952829718704, 351952829718705), (353270017799055, 353270017799056), (353270017799058, 705222847517757), (705222847517759, 705222847517760)]
private def V_n08r210 : PLift (RootOK F_n08r210 I_n08r210 = true) := ⟨by decide +kernel⟩
private def c_n08w336 : PLift ((go 2 F_n08r210 (pp F_n08r210) (ps F_n08r210) 385 0 I_n08r210 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n209 : Ext F_n08r210 385 0 2 :=
  (runD V_n08r210.down c_n08w336.down (by decide) (by decide))

private def c_n08w337 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 385 389 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r211 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (389, 1)]
private def I_n08r211 : List (ℕ × ℕ) := [(0, 1), (3, 933244936242), (933244936244, 933244936245), (936825780555, 936825780556), (936825780558, 1870070716797), (1870070716799, 1870070716800)]
private def V_n08r211 : PLift (RootOK F_n08r211 I_n08r211 = true) := ⟨by decide +kernel⟩
private def c_n08w338 : PLift ((go 2 F_n08r211 (pp F_n08r211) (ps F_n08r211) 391 0 I_n08r211 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n210 : Ext F_n08r211 391 0 2 :=
  (runD V_n08r211.down c_n08w338.down (by decide) (by decide))

private def F_n08r212 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (389, 2)]
private def I_n08r212 : List (ℕ × ℕ) := [(0, 1), (3, 363037075252422), (363037075252424, 363037075252425), (364425228635895, 364425228635896), (364425228635898, 727462303888317), (727462303888319, 727462303888320)]
private def V_n08r212 : PLift (RootOK F_n08r212 I_n08r212 = true) := ⟨by decide +kernel⟩
private def c_n08w339 : PLift ((go 2 F_n08r212 (pp F_n08r212) (ps F_n08r212) 391 0 I_n08r212 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n211 : Ext F_n08r212 391 0 2 :=
  (runD V_n08r212.down c_n08w339.down (by decide) (by decide))

private def c_n08w340 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 391 397 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r213 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (397, 1)]
private def I_n08r213 : List (ℕ × ℕ) := [(0, 1), (3, 952339021242), (952339021244, 952339021245), (956092120515, 956092120516), (956092120518, 1908431141757), (1908431141759, 1908431141760)]
private def V_n08r213 : PLift (RootOK F_n08r213 I_n08r213 = true) := ⟨by decide +kernel⟩
private def c_n08w341 : PLift ((go 2 F_n08r213 (pp F_n08r213) (ps F_n08r213) 399 0 I_n08r213 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n212 : Ext F_n08r213 399 0 2 :=
  (runD V_n08r213.down c_n08w341.down (by decide) (by decide))

private def F_n08r214 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (397, 2)]
private def I_n08r214 : List (ℕ × ℕ) := [(0, 1), (3, 378083386487382), (378083386487384, 378083386487385), (379568571844455, 379568571844456), (379568571844458, 757651958331837), (757651958331839, 757651958331840)]
private def V_n08r214 : PLift (RootOK F_n08r214 I_n08r214 = true) := ⟨by decide +kernel⟩
private def c_n08w342 : PLift ((go 2 F_n08r214 (pp F_n08r214) (ps F_n08r214) 399 0 I_n08r214 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n213 : Ext F_n08r214 399 0 2 :=
  (runD V_n08r214.down c_n08w342.down (by decide) (by decide))

private def c_n08w343 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 399 401 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r215 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (401, 1)]
private def I_n08r215 : List (ℕ × ℕ) := [(0, 1), (3, 961886063742), (961886063744, 961886063745), (965725290495, 965725290496), (965725290498, 1927611354237), (1927611354239, 1927611354240)]
private def V_n08r215 : PLift (RootOK F_n08r215 I_n08r215 = true) := ⟨by decide +kernel⟩
private def c_n08w344 : PLift ((go 2 F_n08r215 (pp F_n08r215) (ps F_n08r215) 403 0 I_n08r215 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n214 : Ext F_n08r215 403 0 2 :=
  (runD V_n08r215.down c_n08w344.down (by decide) (by decide))

private def F_n08r216 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (401, 2)]
private def I_n08r216 : List (ℕ × ℕ) := [(0, 1), (3, 385721106614862), (385721106614864, 385721106614865), (387255841488495, 387255841488496), (387255841488498, 772976948103357), (772976948103359, 772976948103360)]
private def V_n08r216 : PLift (RootOK F_n08r216 I_n08r216 = true) := ⟨by decide +kernel⟩
private def c_n08w345 : PLift ((go 2 F_n08r216 (pp F_n08r216) (ps F_n08r216) 403 0 I_n08r216 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n215 : Ext F_n08r216 403 0 2 :=
  (runD V_n08r216.down c_n08w345.down (by decide) (by decide))

private def c_n08w346 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 403 409 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r217 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (409, 1)]
private def I_n08r217 : List (ℕ × ℕ) := [(0, 1), (3, 980980148742), (980980148744, 980980148745), (984991630455, 984991630456), (984991630458, 1965971779197), (1965971779199, 1965971779200)]
private def V_n08r217 : PLift (RootOK F_n08r217 I_n08r217 = true) := ⟨by decide +kernel⟩
private def c_n08w347 : PLift ((go 2 F_n08r217 (pp F_n08r217) (ps F_n08r217) 411 0 I_n08r217 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n216 : Ext F_n08r217 411 0 2 :=
  (runD V_n08r217.down c_n08w347.down (by decide) (by decide))

private def F_n08r218 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (409, 2)]
private def I_n08r218 : List (ℕ × ℕ) := [(0, 1), (3, 401225675889822), (401225675889824, 401225675889825), (402861576856095, 402861576856096), (402861576856098, 804087252745917), (804087252745919, 804087252745920)]
private def V_n08r218 : PLift (RootOK F_n08r218 I_n08r218 = true) := ⟨by decide +kernel⟩
private def c_n08w348 : PLift ((go 2 F_n08r218 (pp F_n08r218) (ps F_n08r218) 411 0 I_n08r218 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n217 : Ext F_n08r218 411 0 2 :=
  (runD V_n08r218.down c_n08w348.down (by decide) (by decide))

private def c_n08w349 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 411 419 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r219 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (419, 1)]
private def I_n08r219 : List (ℕ × ℕ) := [(0, 1), (3, 1004847754992), (1004847754994, 1004847754995), (1009074555405, 1009074555406), (1009074555408, 2013922310397), (2013922310399, 2013922310400)]
private def V_n08r219 : PLift (RootOK F_n08r219 I_n08r219 = true) := ⟨by decide +kernel⟩
private def c_n08w350 : PLift ((go 2 F_n08r219 (pp F_n08r219) (ps F_n08r219) 421 0 I_n08r219 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n218 : Ext F_n08r219 421 0 2 :=
  (runD V_n08r219.down c_n08w350.down (by decide) (by decide))

private def F_n08r220 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (419, 2)]
private def I_n08r220 : List (ℕ × ℕ) := [(0, 1), (3, 421036004396022), (421036004396024, 421036004396025), (422802238714695, 422802238714696), (422802238714698, 843838243110717), (843838243110719, 843838243110720)]
private def V_n08r220 : PLift (RootOK F_n08r220 I_n08r220 = true) := ⟨by decide +kernel⟩
private def c_n08w351 : PLift ((go 2 F_n08r220 (pp F_n08r220) (ps F_n08r220) 421 0 I_n08r220 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n219 : Ext F_n08r220 421 0 2 :=
  (runD V_n08r220.down c_n08w351.down (by decide) (by decide))

private def F_n08r221 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (421, 1)]
private def I_n08r221 : List (ℕ × ℕ) := [(0, 1), (3, 1009621276242), (1009621276244, 1009621276245), (1013891140395, 1013891140396), (1013891140398, 2023512416637), (2023512416639, 2023512416640)]
private def V_n08r221 : PLift (RootOK F_n08r221 I_n08r221 = true) := ⟨by decide +kernel⟩
private def c_n08w352 : PLift ((go 2 F_n08r221 (pp F_n08r221) (ps F_n08r221) 423 0 I_n08r221 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n220 : Ext F_n08r221 423 0 2 :=
  (runD V_n08r221.down c_n08w352.down (by decide) (by decide))

private def F_n08r222 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (421, 2)]
private def I_n08r222 : List (ℕ × ℕ) := [(0, 1), (3, 425055352352262), (425055352352264, 425055352352265), (426848170106295, 426848170106296), (426848170106298, 851903522458557), (851903522458559, 851903522458560)]
private def V_n08r222 : PLift (RootOK F_n08r222 I_n08r222 = true) := ⟨by decide +kernel⟩
private def c_n08w353 : PLift ((go 2 F_n08r222 (pp F_n08r222) (ps F_n08r222) 423 0 I_n08r222 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n221 : Ext F_n08r222 423 0 2 :=
  (runD V_n08r222.down c_n08w353.down (by decide) (by decide))

private def c_n08w354 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 423 431 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r223 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (431, 1)]
private def I_n08r223 : List (ℕ × ℕ) := [(0, 1), (3, 1033488882492), (1033488882494, 1033488882495), (1037974065345, 1037974065346), (1037974065348, 2071462947837), (2071462947839, 2071462947840)]
private def V_n08r223 : PLift (RootOK F_n08r223 I_n08r223 = true) := ⟨by decide +kernel⟩
private def c_n08w355 : PLift ((go 2 F_n08r223 (pp F_n08r223) (ps F_n08r223) 433 0 I_n08r223 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n222 : Ext F_n08r223 433 0 2 :=
  (runD V_n08r223.down c_n08w355.down (by decide) (by decide))

private def F_n08r224 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (431, 2)]
private def I_n08r224 : List (ℕ × ℕ) := [(0, 1), (3, 445438503408462), (445438503408464, 445438503408465), (447366822163695, 447366822163696), (447366822163698, 892805325572157), (892805325572159, 892805325572160)]
private def V_n08r224 : PLift (RootOK F_n08r224 I_n08r224 = true) := ⟨by decide +kernel⟩
private def c_n08w356 : PLift ((go 2 F_n08r224 (pp F_n08r224) (ps F_n08r224) 433 0 I_n08r224 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n223 : Ext F_n08r224 433 0 2 :=
  (runD V_n08r224.down c_n08w356.down (by decide) (by decide))

private def F_n08r225 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (433, 1)]
private def I_n08r225 : List (ℕ × ℕ) := [(0, 1), (3, 1038262403742), (1038262403744, 1038262403745), (1042790650335, 1042790650336), (1042790650338, 2081053054077), (2081053054079, 2081053054080)]
private def V_n08r225 : PLift (RootOK F_n08r225 I_n08r225 = true) := ⟨by decide +kernel⟩
private def c_n08w357 : PLift ((go 2 F_n08r225 (pp F_n08r225) (ps F_n08r225) 435 0 I_n08r225 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n224 : Ext F_n08r225 435 0 2 :=
  (runD V_n08r225.down c_n08w357.down (by decide) (by decide))

private def F_n08r226 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (433, 2)]
private def I_n08r226 : List (ℕ × ℕ) := [(0, 1), (3, 449572415874702), (449572415874704, 449572415874705), (451528351595055, 451528351595056), (451528351595058, 901100767469757), (901100767469759, 901100767469760)]
private def V_n08r226 : PLift (RootOK F_n08r226 I_n08r226 = true) := ⟨by decide +kernel⟩
private def c_n08w358 : PLift ((go 2 F_n08r226 (pp F_n08r226) (ps F_n08r226) 435 0 I_n08r226 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n225 : Ext F_n08r226 435 0 2 :=
  (runD V_n08r226.down c_n08w358.down (by decide) (by decide))

private def c_n08w359 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 435 439 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r227 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (439, 1)]
private def I_n08r227 : List (ℕ × ℕ) := [(0, 1), (3, 1052582967492), (1052582967494, 1052582967495), (1057240405305, 1057240405306), (1057240405308, 2109823372797), (2109823372799, 2109823372800)]
private def V_n08r227 : PLift (RootOK F_n08r227 I_n08r227 = true) := ⟨by decide +kernel⟩
private def c_n08w360 : PLift ((go 2 F_n08r227 (pp F_n08r227) (ps F_n08r227) 441 0 I_n08r227 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n226 : Ext F_n08r227 441 0 2 :=
  (runD V_n08r227.down c_n08w360.down (by decide) (by decide))

private def F_n08r228 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (439, 2)]
private def I_n08r228 : List (ℕ × ℕ) := [(0, 1), (3, 462088717783422), (462088717783424, 462088717783425), (464128537928895, 464128537928896), (464128537928898, 926217255712317), (926217255712319, 926217255712320)]
private def V_n08r228 : PLift (RootOK F_n08r228 I_n08r228 = true) := ⟨by decide +kernel⟩
private def c_n08w361 : PLift ((go 2 F_n08r228 (pp F_n08r228) (ps F_n08r228) 441 0 I_n08r228 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n227 : Ext F_n08r228 441 0 2 :=
  (runD V_n08r228.down c_n08w361.down (by decide) (by decide))

private def c_n08w362 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 441 443 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r229 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (443, 1)]
private def I_n08r229 : List (ℕ × ℕ) := [(0, 1), (3, 1062130009992), (1062130009994, 1062130009995), (1066873575285, 1066873575286), (1066873575288, 2129003585277), (2129003585279, 2129003585280)]
private def V_n08r229 : PLift (RootOK F_n08r229 I_n08r229 = true) := ⟨by decide +kernel⟩
private def c_n08w363 : PLift ((go 2 F_n08r229 (pp F_n08r229) (ps F_n08r229) 445 0 I_n08r229 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n228 : Ext F_n08r229 445 0 2 :=
  (runD V_n08r229.down c_n08w363.down (by decide) (by decide))

private def F_n08r230 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (443, 2)]
private def I_n08r230 : List (ℕ × ℕ) := [(0, 1), (3, 470528389480902), (470528389480904, 470528389480905), (472624993851255, 472624993851256), (472624993851258, 943153383332157), (943153383332159, 943153383332160)]
private def V_n08r230 : PLift (RootOK F_n08r230 I_n08r230 = true) := ⟨by decide +kernel⟩
private def c_n08w364 : PLift ((go 2 F_n08r230 (pp F_n08r230) (ps F_n08r230) 445 0 I_n08r230 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n229 : Ext F_n08r230 445 0 2 :=
  (runD V_n08r230.down c_n08w364.down (by decide) (by decide))

private def c_n08w365 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 445 449 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r231 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (449, 1)]
private def I_n08r231 : List (ℕ × ℕ) := [(0, 1), (3, 1076450573742), (1076450573744, 1076450573745), (1081323330255, 1081323330256), (1081323330258, 2157773903997), (2157773903999, 2157773904000)]
private def V_n08r231 : PLift (RootOK F_n08r231 I_n08r231 = true) := ⟨by decide +kernel⟩
private def c_n08w366 : PLift ((go 2 F_n08r231 (pp F_n08r231) (ps F_n08r231) 451 0 I_n08r231 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n230 : Ext F_n08r231 451 0 2 :=
  (runD V_n08r231.down c_n08w366.down (by decide) (by decide))

private def F_n08r232 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (449, 2)]
private def I_n08r232 : List (ℕ × ℕ) := [(0, 1), (3, 483331102664622), (483331102664624, 483331102664625), (485514175284495, 485514175284496), (485514175284498, 968845277949117), (968845277949119, 968845277949120)]
private def V_n08r232 : PLift (RootOK F_n08r232 I_n08r232 = true) := ⟨by decide +kernel⟩
private def c_n08w367 : PLift ((go 2 F_n08r232 (pp F_n08r232) (ps F_n08r232) 451 0 I_n08r232 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n231 : Ext F_n08r232 451 0 2 :=
  (runD V_n08r232.down c_n08w367.down (by decide) (by decide))

private def c_n08w368 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 451 457 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r233 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (457, 1)]
private def I_n08r233 : List (ℕ × ℕ) := [(0, 1), (3, 1095544658742), (1095544658744, 1095544658745), (1100589670215, 1100589670216), (1100589670218, 2196134328957), (2196134328959, 2196134328960)]
private def V_n08r233 : PLift (RootOK F_n08r233 I_n08r233 = true) := ⟨by decide +kernel⟩
private def c_n08w369 : PLift ((go 2 F_n08r233 (pp F_n08r233) (ps F_n08r233) 459 0 I_n08r233 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n232 : Ext F_n08r233 459 0 2 :=
  (runD V_n08r233.down c_n08w369.down (by decide) (by decide))

private def F_n08r234 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (457, 2)]
private def I_n08r234 : List (ℕ × ℕ) := [(0, 1), (3, 500668704099582), (500668704099584, 500668704099585), (502969479288255, 502969479288256), (502969479288258, 1003638183387837), (1003638183387839, 1003638183387840)]
private def V_n08r234 : PLift (RootOK F_n08r234 I_n08r234 = true) := ⟨by decide +kernel⟩
private def c_n08w370 : PLift ((go 2 F_n08r234 (pp F_n08r234) (ps F_n08r234) 459 0 I_n08r234 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n233 : Ext F_n08r234 459 0 2 :=
  (runD V_n08r234.down c_n08w370.down (by decide) (by decide))

private def c_n08w371 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 459 461 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r235 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (461, 1)]
private def I_n08r235 : List (ℕ × ℕ) := [(0, 1), (3, 1105091701242), (1105091701244, 1105091701245), (1110222840195, 1110222840196), (1110222840198, 2215314541437), (2215314541439, 2215314541440)]
private def V_n08r235 : PLift (RootOK F_n08r235 I_n08r235 = true) := ⟨by decide +kernel⟩
private def c_n08w372 : PLift ((go 2 F_n08r235 (pp F_n08r235) (ps F_n08r235) 463 0 I_n08r235 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n234 : Ext F_n08r235 463 0 2 :=
  (runD V_n08r235.down c_n08w372.down (by decide) (by decide))

private def F_n08r236 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (461, 2)]
private def I_n08r236 : List (ℕ × ℕ) := [(0, 1), (3, 509452069327062), (509452069327064, 509452069327065), (511812729329895, 511812729329896), (511812729329898, 1021264798656957), (1021264798656959, 1021264798656960)]
private def V_n08r236 : PLift (RootOK F_n08r236 I_n08r236 = true) := ⟨by decide +kernel⟩
private def c_n08w373 : PLift ((go 2 F_n08r236 (pp F_n08r236) (ps F_n08r236) 463 0 I_n08r236 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n235 : Ext F_n08r236 463 0 2 :=
  (runD V_n08r236.down c_n08w373.down (by decide) (by decide))

private def F_n08r237 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (463, 1)]
private def I_n08r237 : List (ℕ × ℕ) := [(0, 1), (3, 1109865222492), (1109865222494, 1109865222495), (1115039425185, 1115039425186), (1115039425188, 2224904647677), (2224904647679, 2224904647680)]
private def V_n08r237 : PLift (RootOK F_n08r237 I_n08r237 = true) := ⟨by decide +kernel⟩
private def c_n08w374 : PLift ((go 2 F_n08r237 (pp F_n08r237) (ps F_n08r237) 465 0 I_n08r237 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n236 : Ext F_n08r237 465 0 2 :=
  (runD V_n08r237.down c_n08w374.down (by decide) (by decide))

private def F_n08r238 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (463, 2)]
private def I_n08r238 : List (ℕ × ℕ) := [(0, 1), (3, 513872393068302), (513872393068304, 513872393068305), (516263253860655, 516263253860656), (516263253860658, 1030135646928957), (1030135646928959, 1030135646928960)]
private def V_n08r238 : PLift (RootOK F_n08r238 I_n08r238 = true) := ⟨by decide +kernel⟩
private def c_n08w375 : PLift ((go 2 F_n08r238 (pp F_n08r238) (ps F_n08r238) 465 0 I_n08r238 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n237 : Ext F_n08r238 465 0 2 :=
  (runD V_n08r238.down c_n08w375.down (by decide) (by decide))

private def c_n08w376 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 465 467 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r239 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (467, 1)]
private def I_n08r239 : List (ℕ × ℕ) := [(0, 1), (3, 1119412264992), (1119412264994, 1119412264995), (1124672595165, 1124672595166), (1124672595168, 2244084860157), (2244084860159, 2244084860160)]
private def V_n08r239 : PLift (RootOK F_n08r239 I_n08r239 = true) := ⟨by decide +kernel⟩
private def c_n08w377 : PLift ((go 2 F_n08r239 (pp F_n08r239) (ps F_n08r239) 469 0 I_n08r239 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n238 : Ext F_n08r239 469 0 2 :=
  (runD V_n08r239.down c_n08w377.down (by decide) (by decide))

private def F_n08r240 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (467, 2)]
private def I_n08r240 : List (ℕ × ℕ) := [(0, 1), (3, 522770322805782), (522770322805784, 522770322805785), (525222101942055, 525222101942056), (525222101942058, 1047992424747837), (1047992424747839, 1047992424747840)]
private def V_n08r240 : PLift (RootOK F_n08r240 I_n08r240 = true) := ⟨by decide +kernel⟩
private def c_n08w378 : PLift ((go 2 F_n08r240 (pp F_n08r240) (ps F_n08r240) 469 0 I_n08r240 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n239 : Ext F_n08r240 469 0 2 :=
  (runD V_n08r240.down c_n08w378.down (by decide) (by decide))

private def c_n08w379 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 469 479 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r241 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (479, 1)]
private def I_n08r241 : List (ℕ × ℕ) := [(0, 1), (3, 1148053392492), (1148053392494, 1148053392495), (1153572105105, 1153572105106), (1153572105108, 2301625497597), (2301625497599, 2301625497600)]
private def V_n08r241 : PLift (RootOK F_n08r241 I_n08r241 = true) := ⟨by decide +kernel⟩
private def c_n08w380 : PLift ((go 2 F_n08r241 (pp F_n08r241) (ps F_n08r241) 481 0 I_n08r241 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n240 : Ext F_n08r241 481 0 2 :=
  (runD V_n08r241.down c_n08w380.down (by decide) (by decide))

private def F_n08r242 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (479, 2)]
private def I_n08r242 : List (ℕ × ℕ) := [(0, 1), (3, 549922370058222), (549922370058224, 549922370058225), (552561038345295, 552561038345296), (552561038345298, 1102483408403517), (1102483408403519, 1102483408403520)]
private def V_n08r242 : PLift (RootOK F_n08r242 I_n08r242 = true) := ⟨by decide +kernel⟩
private def c_n08w381 : PLift ((go 2 F_n08r242 (pp F_n08r242) (ps F_n08r242) 481 0 I_n08r242 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n241 : Ext F_n08r242 481 0 2 :=
  (runD V_n08r242.down c_n08w381.down (by decide) (by decide))

private def c_n08w382 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 481 487 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n08r243 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (487, 1)]
private def I_n08r243 : List (ℕ × ℕ) := [(0, 1), (3, 1167147477492), (1167147477494, 1167147477495), (1172838445065, 1172838445066), (1172838445068, 2339985922557), (2339985922559, 2339985922560)]
private def V_n08r243 : PLift (RootOK F_n08r243 I_n08r243 = true) := ⟨by decide +kernel⟩
private def c_n08w383 : PLift ((go 2 F_n08r243 (pp F_n08r243) (ps F_n08r243) 489 0 I_n08r243 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n242 : Ext F_n08r243 489 0 2 :=
  (runD V_n08r243.down c_n08w383.down (by decide) (by decide))

private def F_n08r244 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 3), (487, 2)]
private def I_n08r244 : List (ℕ × ℕ) := [(0, 1), (3, 568405616593182), (568405616593184, 568405616593185), (571172322746655, 571172322746656), (571172322746658, 1139577939339837), (1139577939339839, 1139577939339840)]
private def V_n08r244 : PLift (RootOK F_n08r244 I_n08r244 = true) := ⟨by decide +kernel⟩
private def c_n08w384 : PLift ((go 2 F_n08r244 (pp F_n08r244) (ps F_n08r244) 489 0 I_n08r244 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n243 : Ext F_n08r244 489 0 2 :=
  (runD V_n08r244.down c_n08w384.down (by decide) (by decide))

private def c_n08w385 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 489 499 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w386 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 499 503 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w387 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 503 509 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w388 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 509 521 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w389 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 521 523 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w390 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 523 541 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w391 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 541 547 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w392 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 547 557 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w393 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 557 563 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w394 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 563 569 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w395 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 569 571 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w396 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 571 587 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w397 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 587 599 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w398 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 599 607 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w399 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 607 619 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w400 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 619 661 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w401 : PLift ((go 3 F_n08r154 (pp F_n08r154) (ps F_n08r154) 661 0 I_n08r154 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n244 : Ext F_n08r154 199 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n08r154.down c_n08w244.down (by decide) (by decide)) (ext_split (ext_peel (p := 227) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n154, n08n155]) (by decide)) (ext_peel (p := 229) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n156, n08n157]) (by decide)))) (ext_split (runD V_n08r154.down c_n08w259.down (by decide) (by decide)) (ext_split (ext_peel (p := 233) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n158, n08n159]) (by decide)) (runD V_n08r154.down c_n08w264.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 239) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n160, n08n161]) (by decide)) (ext_split (ext_peel (p := 241) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n162, n08n163]) (by decide)) (runD V_n08r154.down c_n08w271.down (by decide) (by decide)))) (ext_split (ext_peel (p := 251) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n164, n08n165]) (by decide)) (ext_split (runD V_n08r154.down c_n08w275.down (by decide) (by decide)) (ext_peel (p := 257) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n166, n08n167]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n08r154.down c_n08w278.down (by decide) (by decide)) (ext_split (ext_peel (p := 263) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n168, n08n169]) (by decide)) (runD V_n08r154.down c_n08w281.down (by decide) (by decide)))) (ext_split (ext_peel (p := 269) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n170, n08n171]) (by decide)) (ext_split (ext_peel (p := 271) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n172, n08n173]) (by decide)) (runD V_n08r154.down c_n08w286.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 277) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n174, n08n175]) (by decide)) (ext_split (runD V_n08r154.down c_n08w289.down (by decide) (by decide)) (ext_peel (p := 281) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n176, n08n177]) (by decide)))) (ext_split (ext_peel (p := 283) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n178, n08n179]) (by decide)) (ext_split (runD V_n08r154.down c_n08w294.down (by decide) (by decide)) (ext_peel (p := 293) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n180, n08n181]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n08r154.down c_n08w297.down (by decide) (by decide)) (ext_split (ext_peel (p := 307) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n182, n08n183]) (by decide)) (runD V_n08r154.down c_n08w300.down (by decide) (by decide)))) (ext_split (ext_peel (p := 311) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n184, n08n185]) (by decide)) (ext_split (ext_peel (p := 313) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n186, n08n187]) (by decide)) (runD V_n08r154.down c_n08w305.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 317) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n188, n08n189]) (by decide)) (ext_split (runD V_n08r154.down c_n08w308.down (by decide) (by decide)) (ext_peel (p := 331) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n190, n08n191]) (by decide)))) (ext_split (runD V_n08r154.down c_n08w311.down (by decide) (by decide)) (ext_split (ext_peel (p := 337) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n192, n08n193]) (by decide)) (runD V_n08r154.down c_n08w314.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 347) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n194, n08n195]) (by decide)) (ext_split (ext_peel (p := 349) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n196, n08n197]) (by decide)) (runD V_n08r154.down c_n08w319.down (by decide) (by decide)))) (ext_split (ext_peel (p := 353) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n198, n08n199]) (by decide)) (ext_split (runD V_n08r154.down c_n08w322.down (by decide) (by decide)) (ext_peel (p := 359) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n200, n08n201]) (by decide))))) (ext_split (ext_split (runD V_n08r154.down c_n08w325.down (by decide) (by decide)) (ext_split (ext_peel (p := 367) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n202, n08n203]) (by decide)) (runD V_n08r154.down c_n08w328.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 373) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n204, n08n205]) (by decide)) (runD V_n08r154.down c_n08w331.down (by decide) (by decide))) (ext_split (ext_peel (p := 379) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n206, n08n207]) (by decide)) (runD V_n08r154.down c_n08w334.down (by decide) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 383) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n208, n08n209]) (by decide)) (ext_split (runD V_n08r154.down c_n08w337.down (by decide) (by decide)) (ext_peel (p := 389) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n210, n08n211]) (by decide)))) (ext_split (runD V_n08r154.down c_n08w340.down (by decide) (by decide)) (ext_split (ext_peel (p := 397) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n212, n08n213]) (by decide)) (runD V_n08r154.down c_n08w343.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 401) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n214, n08n215]) (by decide)) (ext_split (runD V_n08r154.down c_n08w346.down (by decide) (by decide)) (ext_peel (p := 409) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n216, n08n217]) (by decide)))) (ext_split (runD V_n08r154.down c_n08w349.down (by decide) (by decide)) (ext_split (ext_peel (p := 419) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n218, n08n219]) (by decide)) (ext_peel (p := 421) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n220, n08n221]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n08r154.down c_n08w354.down (by decide) (by decide)) (ext_split (ext_peel (p := 431) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n222, n08n223]) (by decide)) (ext_peel (p := 433) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n224, n08n225]) (by decide)))) (ext_split (runD V_n08r154.down c_n08w359.down (by decide) (by decide)) (ext_split (ext_peel (p := 439) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n226, n08n227]) (by decide)) (runD V_n08r154.down c_n08w362.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 443) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n228, n08n229]) (by decide)) (ext_split (runD V_n08r154.down c_n08w365.down (by decide) (by decide)) (ext_peel (p := 449) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n230, n08n231]) (by decide)))) (ext_split (runD V_n08r154.down c_n08w368.down (by decide) (by decide)) (ext_split (ext_peel (p := 457) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n232, n08n233]) (by decide)) (runD V_n08r154.down c_n08w371.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 461) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n234, n08n235]) (by decide)) (ext_split (ext_peel (p := 463) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n236, n08n237]) (by decide)) (runD V_n08r154.down c_n08w376.down (by decide) (by decide)))) (ext_split (ext_peel (p := 467) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n238, n08n239]) (by decide)) (ext_split (runD V_n08r154.down c_n08w379.down (by decide) (by decide)) (ext_peel (p := 479) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n240, n08n241]) (by decide))))) (ext_split (ext_split (runD V_n08r154.down c_n08w382.down (by decide) (by decide)) (ext_split (ext_peel (p := 487) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n08n242, n08n243]) (by decide)) (runD V_n08r154.down c_n08w385.down (by decide) (by decide)))) (ext_split (runD V_n08r154.down c_n08w386.down (by decide) (by decide)) (ext_split (runD V_n08r154.down c_n08w387.down (by decide) (by decide)) (runD V_n08r154.down c_n08w388.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n08r154.down c_n08w389.down (by decide) (by decide)) (ext_split (runD V_n08r154.down c_n08w390.down (by decide) (by decide)) (runD V_n08r154.down c_n08w391.down (by decide) (by decide)))) (ext_split (runD V_n08r154.down c_n08w392.down (by decide) (by decide)) (ext_split (runD V_n08r154.down c_n08w393.down (by decide) (by decide)) (runD V_n08r154.down c_n08w394.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n08r154.down c_n08w395.down (by decide) (by decide)) (ext_split (runD V_n08r154.down c_n08w396.down (by decide) (by decide)) (runD V_n08r154.down c_n08w397.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n08r154.down c_n08w398.down (by decide) (by decide)) (runD V_n08r154.down c_n08w399.down (by decide) (by decide))) (ext_split (runD V_n08r154.down c_n08w400.down (by decide) (by decide)) (runD V_n08r154.down c_n08w401.down (by decide) (by decide)))))))))

private def F_n08r245 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 4)]
private def I_n08r245 : List (ℕ × ℕ) := [(0, 1), (3, 470191843746), (470191843748, 470191843749), (474433621515, 474433621516), (474433621518, 944625465261), (944625465263, 944625465264)]
private def V_n08r245 : PLift (RootOK F_n08r245 I_n08r245 = true) := ⟨by decide +kernel⟩
private def c_n08w402 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 199 257 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w403 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 257 263 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w404 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 263 269 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w405 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 269 271 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w406 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 271 277 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w407 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 277 281 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w408 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 281 283 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w409 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 283 293 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w410 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 293 307 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w411 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 307 311 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w412 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 311 313 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w413 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 313 317 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w414 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 317 331 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w415 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 331 337 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w416 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 337 347 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w417 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 347 349 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w418 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 349 353 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w419 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 353 359 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w420 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 359 367 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w421 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 367 373 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w422 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 373 379 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w423 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 379 383 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w424 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 383 389 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w425 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 389 397 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w426 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 397 401 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w427 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 401 409 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w428 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 409 419 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w429 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 419 421 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w430 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 421 431 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w431 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 431 433 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w432 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 433 439 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w433 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 439 443 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w434 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 443 449 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w435 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 449 457 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w436 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 457 461 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w437 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 461 463 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w438 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 463 467 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w439 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 467 479 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w440 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 479 491 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w441 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 491 503 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w442 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 503 521 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w443 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 521 541 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w444 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 541 563 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w445 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 563 587 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w446 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 587 617 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n08w447 : PLift ((go 3 F_n08r245 (pp F_n08r245) (ps F_n08r245) 617 0 I_n08r245 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n245 : Ext F_n08r245 199 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n08r245.down c_n08w402.down (by decide) (by decide)) (runD V_n08r245.down c_n08w403.down (by decide) (by decide))) (ext_split (runD V_n08r245.down c_n08w404.down (by decide) (by decide)) (ext_split (runD V_n08r245.down c_n08w405.down (by decide) (by decide)) (runD V_n08r245.down c_n08w406.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n08r245.down c_n08w407.down (by decide) (by decide)) (ext_split (runD V_n08r245.down c_n08w408.down (by decide) (by decide)) (runD V_n08r245.down c_n08w409.down (by decide) (by decide)))) (ext_split (runD V_n08r245.down c_n08w410.down (by decide) (by decide)) (ext_split (runD V_n08r245.down c_n08w411.down (by decide) (by decide)) (runD V_n08r245.down c_n08w412.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n08r245.down c_n08w413.down (by decide) (by decide)) (ext_split (runD V_n08r245.down c_n08w414.down (by decide) (by decide)) (runD V_n08r245.down c_n08w415.down (by decide) (by decide)))) (ext_split (runD V_n08r245.down c_n08w416.down (by decide) (by decide)) (ext_split (runD V_n08r245.down c_n08w417.down (by decide) (by decide)) (runD V_n08r245.down c_n08w418.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n08r245.down c_n08w419.down (by decide) (by decide)) (ext_split (runD V_n08r245.down c_n08w420.down (by decide) (by decide)) (runD V_n08r245.down c_n08w421.down (by decide) (by decide)))) (ext_split (runD V_n08r245.down c_n08w422.down (by decide) (by decide)) (ext_split (runD V_n08r245.down c_n08w423.down (by decide) (by decide)) (runD V_n08r245.down c_n08w424.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n08r245.down c_n08w425.down (by decide) (by decide)) (runD V_n08r245.down c_n08w426.down (by decide) (by decide))) (ext_split (runD V_n08r245.down c_n08w427.down (by decide) (by decide)) (ext_split (runD V_n08r245.down c_n08w428.down (by decide) (by decide)) (runD V_n08r245.down c_n08w429.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n08r245.down c_n08w430.down (by decide) (by decide)) (ext_split (runD V_n08r245.down c_n08w431.down (by decide) (by decide)) (runD V_n08r245.down c_n08w432.down (by decide) (by decide)))) (ext_split (runD V_n08r245.down c_n08w433.down (by decide) (by decide)) (ext_split (runD V_n08r245.down c_n08w434.down (by decide) (by decide)) (runD V_n08r245.down c_n08w435.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n08r245.down c_n08w436.down (by decide) (by decide)) (ext_split (runD V_n08r245.down c_n08w437.down (by decide) (by decide)) (runD V_n08r245.down c_n08w438.down (by decide) (by decide)))) (ext_split (runD V_n08r245.down c_n08w439.down (by decide) (by decide)) (ext_split (runD V_n08r245.down c_n08w440.down (by decide) (by decide)) (runD V_n08r245.down c_n08w441.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n08r245.down c_n08w442.down (by decide) (by decide)) (ext_split (runD V_n08r245.down c_n08w443.down (by decide) (by decide)) (runD V_n08r245.down c_n08w444.down (by decide) (by decide)))) (ext_split (runD V_n08r245.down c_n08w445.down (by decide) (by decide)) (ext_split (runD V_n08r245.down c_n08w446.down (by decide) (by decide)) (runD V_n08r245.down c_n08w447.down (by decide) (by decide))))))))

private def F_n08r246 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 5)]
private def I_n08r246 : List (ℕ × ℕ) := [(0, 1), (3, 92627793219174), (92627793219176, 92627793219177), (93463423438455, 93463423438456), (93463423438458, 186091216657629), (186091216657631, 186091216657632)]
private def V_n08r246 : PLift (RootOK F_n08r246 I_n08r246 = true) := ⟨by decide +kernel⟩
private def c_n08w448 : PLift ((go 3 F_n08r246 (pp F_n08r246) (ps F_n08r246) 199 0 I_n08r246 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n08n246 : Ext F_n08r246 199 0 3 :=
  (runD V_n08r246.down c_n08w448.down (by decide) (by decide))

private lemma k_0 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (191, 2, true)] 193 0 3 (10 ^ 21) :=
  linkI (p := 191) (a := 2) (ex := true) (fun e _ hex => by obtain rfl := hex rfl; exact n08n153)

private lemma k_1 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (197, 3, false)] 199 0 3 (10 ^ 21) :=
  linkI (p := 197) (a := 3) (ex := false) (fun e hae _ => ext_from (E := 5) (by norm_num) (by decide) (fun e h1 h2 => by interval_cases e; exacts [n08n244, n08n245, n08n246]) e hae)

end Erdos470S173Ln08

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1.H3]
  exact ⟨Erdos470S173Ln08.k_0, Erdos470S173Ln08.k_1⟩
