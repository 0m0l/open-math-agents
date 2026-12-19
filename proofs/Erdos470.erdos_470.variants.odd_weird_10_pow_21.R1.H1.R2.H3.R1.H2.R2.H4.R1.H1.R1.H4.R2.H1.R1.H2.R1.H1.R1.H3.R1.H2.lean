import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H3_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H3.R1.H2: odd weird numbers below 10^21 with prefix 3^2*5*7 and first new prime and exponent as listed in the statement. A kernel-checked exhaustive search over the remaining primes with abundance and size caps, ending at every abundant end in a pseudoperfect witness or a non-deficient proper divisor; the last prime is handled through subset-sum interval lists; the search is cut into small PLift checks joined by window-split and peel lemmas. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of `bdolan02` (PRs 235310, 235023). -/
namespace Erdos470S173Ln13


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

private def F_n13r0 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3)]
private def I_n13r0 : List (ℕ × ℕ) := [(0, 1), (3, 1792325652), (1792325654, 1792325655), (1806631785, 1806631786), (1806631788, 3598957437), (3598957439, 3598957440)]
private def V_n13r0 : PLift (RootOK F_n13r0 I_n13r0 = true) := ⟨by decide +kernel⟩
private def c_n13w0 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 181 257 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r1 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (257, 1)]
private def I_n13r1 : List (ℕ × ℕ) := [(0, 1), (3, 464226650772), (464226650774, 464226650775), (464304368745, 464304368746), (464304368748, 928531019517), (928531019519, 928531019520)]
private def V_n13r1 : PLift (RootOK F_n13r1 I_n13r1 = true) := ⟨by decide +kernel⟩
private def c_n13w1 : PLift ((go 2 F_n13r1 (pp F_n13r1) (ps F_n13r1) 259 13927 I_n13r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w2 : PLift ((go 2 F_n13r1 (pp F_n13r1) (ps F_n13r1) 13927 15817 I_n13r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w3 : PLift ((go 2 F_n13r1 (pp F_n13r1) (ps F_n13r1) 15817 17801 I_n13r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w4 : PLift ((go 2 F_n13r1 (pp F_n13r1) (ps F_n13r1) 17801 19747 I_n13r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w5 : PLift ((go 2 F_n13r1 (pp F_n13r1) (ps F_n13r1) 19747 21647 I_n13r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w6 : PLift ((go 2 F_n13r1 (pp F_n13r1) (ps F_n13r1) 21647 23597 I_n13r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w7 : PLift ((go 2 F_n13r1 (pp F_n13r1) (ps F_n13r1) 23597 0 I_n13r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n0 : Ext F_n13r1 259 0 2 :=
  (ext_split (ext_split (runD V_n13r1.down c_n13w1.down (by decide) (by decide)) (ext_split (runD V_n13r1.down c_n13w2.down (by decide) (by decide)) (runD V_n13r1.down c_n13w3.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n13r1.down c_n13w4.down (by decide) (by decide)) (runD V_n13r1.down c_n13w5.down (by decide) (by decide))) (ext_split (runD V_n13r1.down c_n13w6.down (by decide) (by decide)) (runD V_n13r1.down c_n13w7.down (by decide) (by decide)))))

private def F_n13r2 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (257, 2)]
private def I_n13r2 : List (ℕ × ℕ) := [(0, 1), (3, 119309848206612), (119309848206614, 119309848206615), (119326222767465, 119326222767466), (119326222767468, 238636070974077), (238636070974079, 238636070974080)]
private def V_n13r2 : PLift (RootOK F_n13r2 I_n13r2 = true) := ⟨by decide +kernel⟩
private def c_n13w8 : PLift ((go 2 F_n13r2 (pp F_n13r2) (ps F_n13r2) 259 0 I_n13r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n1 : Ext F_n13r2 259 0 2 :=
  (runD V_n13r2.down c_n13w8.down (by decide) (by decide))

private def c_n13w9 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 259 263 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (263, 1)]
private def I_n13r3 : List (ℕ × ℕ) := [(0, 1), (3, 474980604702), (474980604704, 474980604705), (475144159455, 475144159456), (475144159458, 950124764157), (950124764159, 950124764160)]
private def V_n13r3 : PLift (RootOK F_n13r3 I_n13r3 = true) := ⟨by decide +kernel⟩
private def c_n13w10 : PLift ((go 2 F_n13r3 (pp F_n13r3) (ps F_n13r3) 265 7687 I_n13r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w11 : PLift ((go 2 F_n13r3 (pp F_n13r3) (ps F_n13r3) 7687 9533 I_n13r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w12 : PLift ((go 2 F_n13r3 (pp F_n13r3) (ps F_n13r3) 9533 11447 I_n13r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w13 : PLift ((go 2 F_n13r3 (pp F_n13r3) (ps F_n13r3) 11447 0 I_n13r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n2 : Ext F_n13r3 265 0 2 :=
  (ext_split (ext_split (runD V_n13r3.down c_n13w10.down (by decide) (by decide)) (runD V_n13r3.down c_n13w11.down (by decide) (by decide))) (ext_split (runD V_n13r3.down c_n13w12.down (by decide) (by decide)) (runD V_n13r3.down c_n13w13.down (by decide) (by decide))))

private def F_n13r4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (263, 2)]
private def I_n13r4 : List (ℕ × ℕ) := [(0, 1), (3, 124923497994852), (124923497994854, 124923497994855), (124962913936665, 124962913936666), (124962913936668, 249886411931517), (249886411931519, 249886411931520)]
private def V_n13r4 : PLift (RootOK F_n13r4 I_n13r4 = true) := ⟨by decide +kernel⟩
private def c_n13w14 : PLift ((go 2 F_n13r4 (pp F_n13r4) (ps F_n13r4) 265 0 I_n13r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n3 : Ext F_n13r4 265 0 2 :=
  (runD V_n13r4.down c_n13w14.down (by decide) (by decide))

private def c_n13w15 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 265 269 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r5 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (269, 1)]
private def I_n13r5 : List (ℕ × ℕ) := [(0, 1), (3, 485734558632), (485734558634, 485734558635), (485983950165, 485983950166), (485983950168, 971718508797), (971718508799, 971718508800)]
private def V_n13r5 : PLift (RootOK F_n13r5 I_n13r5 = true) := ⟨by decide +kernel⟩
private def c_n13w16 : PLift ((go 2 F_n13r5 (pp F_n13r5) (ps F_n13r5) 271 5711 I_n13r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w17 : PLift ((go 2 F_n13r5 (pp F_n13r5) (ps F_n13r5) 5711 7571 I_n13r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w18 : PLift ((go 2 F_n13r5 (pp F_n13r5) (ps F_n13r5) 7571 0 I_n13r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n4 : Ext F_n13r5 271 0 2 :=
  (ext_split (runD V_n13r5.down c_n13w16.down (by decide) (by decide)) (ext_split (runD V_n13r5.down c_n13w17.down (by decide) (by decide)) (runD V_n13r5.down c_n13w18.down (by decide) (by decide))))

private def F_n13r6 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (269, 2)]
private def I_n13r6 : List (ℕ × ℕ) := [(0, 1), (3, 130666195230252), (130666195230254, 130666195230255), (130729682594385, 130729682594386), (130729682594388, 261395877824637), (261395877824639, 261395877824640)]
private def V_n13r6 : PLift (RootOK F_n13r6 I_n13r6 = true) := ⟨by decide +kernel⟩
private def c_n13w19 : PLift ((go 2 F_n13r6 (pp F_n13r6) (ps F_n13r6) 271 0 I_n13r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n5 : Ext F_n13r6 271 0 2 :=
  (runD V_n13r6.down c_n13w19.down (by decide) (by decide))

private def F_n13r7 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (271, 1)]
private def I_n13r7 : List (ℕ × ℕ) := [(0, 1), (3, 489319209942), (489319209944, 489319209945), (489597213735, 489597213736), (489597213738, 978916423677), (978916423679, 978916423680)]
private def V_n13r7 : PLift (RootOK F_n13r7 I_n13r7 = true) := ⟨by decide +kernel⟩
private def c_n13w20 : PLift ((go 2 F_n13r7 (pp F_n13r7) (ps F_n13r7) 273 5337 I_n13r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w21 : PLift ((go 2 F_n13r7 (pp F_n13r7) (ps F_n13r7) 5337 0 I_n13r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n6 : Ext F_n13r7 273 0 2 :=
  (ext_split (runD V_n13r7.down c_n13w20.down (by decide) (by decide)) (runD V_n13r7.down c_n13w21.down (by decide) (by decide)))

private def F_n13r8 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (271, 2)]
private def I_n13r8 : List (ℕ × ℕ) := [(0, 1), (3, 132609104852532), (132609104852534, 132609104852535), (132680844922185, 132680844922186), (132680844922188, 265289949774717), (265289949774719, 265289949774720)]
private def V_n13r8 : PLift (RootOK F_n13r8 I_n13r8 = true) := ⟨by decide +kernel⟩
private def c_n13w22 : PLift ((go 2 F_n13r8 (pp F_n13r8) (ps F_n13r8) 273 0 I_n13r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n7 : Ext F_n13r8 273 0 2 :=
  (runD V_n13r8.down c_n13w22.down (by decide) (by decide))

private def c_n13w23 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 273 277 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r9 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (277, 1)]
private def I_n13r9 : List (ℕ × ℕ) := [(0, 1), (3, 500073163872), (500073163874, 500073163875), (500437004445, 500437004446), (500437004448, 1000510168317), (1000510168319, 1000510168320)]
private def V_n13r9 : PLift (RootOK F_n13r9 I_n13r9 = true) := ⟨by decide +kernel⟩
private def c_n13w24 : PLift ((go 2 F_n13r9 (pp F_n13r9) (ps F_n13r9) 279 4561 I_n13r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w25 : PLift ((go 2 F_n13r9 (pp F_n13r9) (ps F_n13r9) 4561 0 I_n13r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n8 : Ext F_n13r9 279 0 2 :=
  (ext_split (runD V_n13r9.down c_n13w24.down (by decide) (by decide)) (runD V_n13r9.down c_n13w25.down (by decide) (by decide)))

private def F_n13r10 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (277, 2)]
private def I_n13r10 : List (ℕ × ℕ) := [(0, 1), (3, 138523865350812), (138523865350814, 138523865350815), (138621050231265, 138621050231266), (138621050231268, 277144915582077), (277144915582079, 277144915582080)]
private def V_n13r10 : PLift (RootOK F_n13r10 I_n13r10 = true) := ⟨by decide +kernel⟩
private def c_n13w26 : PLift ((go 2 F_n13r10 (pp F_n13r10) (ps F_n13r10) 279 0 I_n13r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n9 : Ext F_n13r10 279 0 2 :=
  (runD V_n13r10.down c_n13w26.down (by decide) (by decide))

private def c_n13w27 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 279 281 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r11 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (281, 1)]
private def I_n13r11 : List (ℕ × ℕ) := [(0, 1), (3, 507242466492), (507242466494, 507242466495), (507663531585, 507663531586), (507663531588, 1014905998077), (1014905998079, 1014905998080)]
private def V_n13r11 : PLift (RootOK F_n13r11 I_n13r11 = true) := ⟨by decide +kernel⟩
private def c_n13w28 : PLift ((go 2 F_n13r11 (pp F_n13r11) (ps F_n13r11) 283 4219 I_n13r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w29 : PLift ((go 2 F_n13r11 (pp F_n13r11) (ps F_n13r11) 4219 0 I_n13r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n10 : Ext F_n13r11 283 0 2 :=
  (ext_split (runD V_n13r11.down c_n13w28.down (by decide) (by decide)) (runD V_n13r11.down c_n13w29.down (by decide) (by decide)))

private def F_n13r12 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (281, 2)]
private def I_n13r12 : List (ℕ × ℕ) := [(0, 1), (3, 142538732042532), (142538732042534, 142538732042535), (142653452375385, 142653452375386), (142653452375388, 285192184417917), (285192184417919, 285192184417920)]
private def V_n13r12 : PLift (RootOK F_n13r12 I_n13r12 = true) := ⟨by decide +kernel⟩
private def c_n13w30 : PLift ((go 2 F_n13r12 (pp F_n13r12) (ps F_n13r12) 283 0 I_n13r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n11 : Ext F_n13r12 283 0 2 :=
  (runD V_n13r12.down c_n13w30.down (by decide) (by decide))

private def F_n13r13 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (283, 1)]
private def I_n13r13 : List (ℕ × ℕ) := [(0, 1), (3, 510827117802), (510827117804, 510827117805), (511276795155, 511276795156), (511276795158, 1022103912957), (1022103912959, 1022103912960)]
private def V_n13r13 : PLift (RootOK F_n13r13 I_n13r13 = true) := ⟨by decide +kernel⟩
private def c_n13w31 : PLift ((go 2 F_n13r13 (pp F_n13r13) (ps F_n13r13) 285 4031 I_n13r13 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w32 : PLift ((go 2 F_n13r13 (pp F_n13r13) (ps F_n13r13) 4031 0 I_n13r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n12 : Ext F_n13r13 285 0 2 :=
  (ext_split (runD V_n13r13.down c_n13w31.down (by decide) (by decide)) (runD V_n13r13.down c_n13w32.down (by decide) (by decide)))

private def F_n13r14 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (283, 2)]
private def I_n13r14 : List (ℕ × ℕ) := [(0, 1), (3, 144567673296252), (144567673296254, 144567673296255), (144691333028865, 144691333028866), (144691333028868, 289259006325117), (289259006325119, 289259006325120)]
private def V_n13r14 : PLift (RootOK F_n13r14 I_n13r14 = true) := ⟨by decide +kernel⟩
private def c_n13w33 : PLift ((go 2 F_n13r14 (pp F_n13r14) (ps F_n13r14) 285 0 I_n13r14 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n13 : Ext F_n13r14 285 0 2 :=
  (runD V_n13r14.down c_n13w33.down (by decide) (by decide))

private def c_n13w34 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 285 293 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r15 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (293, 1)]
private def I_n13r15 : List (ℕ × ℕ) := [(0, 1), (3, 528750374352), (528750374354, 528750374355), (529343113005, 529343113006), (529343113008, 1058093487357), (1058093487359, 1058093487360)]
private def V_n13r15 : PLift (RootOK F_n13r15 I_n13r15 = true) := ⟨by decide +kernel⟩
private def c_n13w35 : PLift ((go 2 F_n13r15 (pp F_n13r15) (ps F_n13r15) 295 0 I_n13r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n14 : Ext F_n13r15 295 0 2 :=
  (runD V_n13r15.down c_n13w35.down (by decide) (by decide))

private def F_n13r16 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (293, 2)]
private def I_n13r16 : List (ℕ × ℕ) := [(0, 1), (3, 154927458643452), (154927458643454, 154927458643455), (155097532110465, 155097532110466), (155097532110468, 310024990753917), (310024990753919, 310024990753920)]
private def V_n13r16 : PLift (RootOK F_n13r16 I_n13r16 = true) := ⟨by decide +kernel⟩
private def c_n13w36 : PLift ((go 2 F_n13r16 (pp F_n13r16) (ps F_n13r16) 295 0 I_n13r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n15 : Ext F_n13r16 295 0 2 :=
  (runD V_n13r16.down c_n13w36.down (by decide) (by decide))

private def c_n13w37 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 295 307 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r17 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (307, 1)]
private def I_n13r17 : List (ℕ × ℕ) := [(0, 1), (3, 553842933522), (553842933524, 553842933525), (554635957995, 554635957996), (554635957998, 1108478891517), (1108478891519, 1108478891520)]
private def V_n13r17 : PLift (RootOK F_n13r17 I_n13r17 = true) := ⟨by decide +kernel⟩
private def c_n13w38 : PLift ((go 2 F_n13r17 (pp F_n13r17) (ps F_n13r17) 309 0 I_n13r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n16 : Ext F_n13r17 309 0 2 :=
  (runD V_n13r17.down c_n13w38.down (by decide) (by decide))

private def F_n13r18 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (307, 2)]
private def I_n13r18 : List (ℕ × ℕ) := [(0, 1), (3, 170033379549612), (170033379549614, 170033379549615), (170273239104465, 170273239104466), (170273239104468, 340306618654077), (340306618654079, 340306618654080)]
private def V_n13r18 : PLift (RootOK F_n13r18 I_n13r18 = true) := ⟨by decide +kernel⟩
private def c_n13w39 : PLift ((go 2 F_n13r18 (pp F_n13r18) (ps F_n13r18) 309 0 I_n13r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n17 : Ext F_n13r18 309 0 2 :=
  (runD V_n13r18.down c_n13w39.down (by decide) (by decide))

private def c_n13w40 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 309 311 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r19 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (311, 1)]
private def I_n13r19 : List (ℕ × ℕ) := [(0, 1), (3, 561012236142), (561012236144, 561012236145), (561862485135, 561862485136), (561862485138, 1122874721277), (1122874721279, 1122874721280)]
private def V_n13r19 : PLift (RootOK F_n13r19 I_n13r19 = true) := ⟨by decide +kernel⟩
private def c_n13w41 : PLift ((go 2 F_n13r19 (pp F_n13r19) (ps F_n13r19) 313 0 I_n13r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n18 : Ext F_n13r19 313 0 2 :=
  (runD V_n13r19.down c_n13w41.down (by decide) (by decide))

private def F_n13r20 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (311, 2)]
private def I_n13r20 : List (ℕ × ℕ) := [(0, 1), (3, 174478404398532), (174478404398534, 174478404398535), (174739232876985, 174739232876986), (174739232876988, 349217637275517), (349217637275519, 349217637275520)]
private def V_n13r20 : PLift (RootOK F_n13r20 I_n13r20 = true) := ⟨by decide +kernel⟩
private def c_n13w42 : PLift ((go 2 F_n13r20 (pp F_n13r20) (ps F_n13r20) 313 0 I_n13r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n19 : Ext F_n13r20 313 0 2 :=
  (runD V_n13r20.down c_n13w42.down (by decide) (by decide))

private def F_n13r21 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (313, 1)]
private def I_n13r21 : List (ℕ × ℕ) := [(0, 1), (3, 564596887452), (564596887454, 564596887455), (565475748705, 565475748706), (565475748708, 1130072636157), (1130072636159, 1130072636160)]
private def V_n13r21 : PLift (RootOK F_n13r21 I_n13r21 = true) := ⟨by decide +kernel⟩
private def c_n13w43 : PLift ((go 2 F_n13r21 (pp F_n13r21) (ps F_n13r21) 315 0 I_n13r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n20 : Ext F_n13r21 315 0 2 :=
  (runD V_n13r21.down c_n13w43.down (by decide) (by decide))

private def F_n13r22 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (313, 2)]
private def I_n13r22 : List (ℕ × ℕ) := [(0, 1), (3, 176722424730852), (176722424730854, 176722424730855), (176993909344665, 176993909344666), (176993909344668, 353716334075517), (353716334075519, 353716334075520)]
private def V_n13r22 : PLift (RootOK F_n13r22 I_n13r22 = true) := ⟨by decide +kernel⟩
private def c_n13w44 : PLift ((go 2 F_n13r22 (pp F_n13r22) (ps F_n13r22) 315 0 I_n13r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n21 : Ext F_n13r22 315 0 2 :=
  (runD V_n13r22.down c_n13w44.down (by decide) (by decide))

private def c_n13w45 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 315 317 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r23 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (317, 1)]
private def I_n13r23 : List (ℕ × ℕ) := [(0, 1), (3, 571766190072), (571766190074, 571766190075), (572702275845, 572702275846), (572702275848, 1144468465917), (1144468465919, 1144468465920)]
private def V_n13r23 : PLift (RootOK F_n13r23 I_n13r23 = true) := ⟨by decide +kernel⟩
private def c_n13w46 : PLift ((go 2 F_n13r23 (pp F_n13r23) (ps F_n13r23) 319 0 I_n13r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n22 : Ext F_n13r23 319 0 2 :=
  (runD V_n13r23.down c_n13w46.down (by decide) (by decide))

private def F_n13r24 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (317, 2)]
private def I_n13r24 : List (ℕ × ℕ) := [(0, 1), (3, 181253481211212), (181253481211214, 181253481211215), (181546621442865, 181546621442866), (181546621442868, 362800102654077), (362800102654079, 362800102654080)]
private def V_n13r24 : PLift (RootOK F_n13r24 I_n13r24 = true) := ⟨by decide +kernel⟩
private def c_n13w47 : PLift ((go 2 F_n13r24 (pp F_n13r24) (ps F_n13r24) 319 0 I_n13r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n23 : Ext F_n13r24 319 0 2 :=
  (runD V_n13r24.down c_n13w47.down (by decide) (by decide))

private def c_n13w48 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 319 331 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r25 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (331, 1)]
private def I_n13r25 : List (ℕ × ℕ) := [(0, 1), (3, 596858749242), (596858749244, 596858749245), (597995120835, 597995120836), (597995120838, 1194853870077), (1194853870079, 1194853870080)]
private def V_n13r25 : PLift (RootOK F_n13r25 I_n13r25 = true) := ⟨by decide +kernel⟩
private def c_n13w49 : PLift ((go 2 F_n13r25 (pp F_n13r25) (ps F_n13r25) 333 0 I_n13r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n24 : Ext F_n13r25 333 0 2 :=
  (runD V_n13r25.down c_n13w49.down (by decide) (by decide))

private def F_n13r26 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (331, 2)]
private def I_n13r26 : List (ℕ × ℕ) := [(0, 1), (3, 197563844957532), (197563844957534, 197563844957535), (197936384996385, 197936384996386), (197936384996388, 395500229953917), (395500229953919, 395500229953920)]
private def V_n13r26 : PLift (RootOK F_n13r26 I_n13r26 = true) := ⟨by decide +kernel⟩
private def c_n13w50 : PLift ((go 2 F_n13r26 (pp F_n13r26) (ps F_n13r26) 333 0 I_n13r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n25 : Ext F_n13r26 333 0 2 :=
  (runD V_n13r26.down c_n13w50.down (by decide) (by decide))

private def c_n13w51 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 333 337 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r27 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (337, 1)]
private def I_n13r27 : List (ℕ × ℕ) := [(0, 1), (3, 607612703172), (607612703174, 607612703175), (608834911545, 608834911546), (608834911548, 1216447614717), (1216447614719, 1216447614720)]
private def V_n13r27 : PLift (RootOK F_n13r27 I_n13r27 = true) := ⟨by decide +kernel⟩
private def c_n13w52 : PLift ((go 2 F_n13r27 (pp F_n13r27) (ps F_n13r27) 339 0 I_n13r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n26 : Ext F_n13r27 339 0 2 :=
  (runD V_n13r27.down c_n13w52.down (by decide) (by decide))

private def F_n13r28 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (337, 2)]
private def I_n13r28 : List (ℕ × ℕ) := [(0, 1), (3, 204769079927412), (204769079927414, 204769079927415), (205177365190665, 205177365190666), (205177365190668, 409946445118077), (409946445118079, 409946445118080)]
private def V_n13r28 : PLift (RootOK F_n13r28 I_n13r28 = true) := ⟨by decide +kernel⟩
private def c_n13w53 : PLift ((go 2 F_n13r28 (pp F_n13r28) (ps F_n13r28) 339 0 I_n13r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n27 : Ext F_n13r28 339 0 2 :=
  (runD V_n13r28.down c_n13w53.down (by decide) (by decide))

private def c_n13w54 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 339 347 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r29 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (347, 1)]
private def I_n13r29 : List (ℕ × ℕ) := [(0, 1), (3, 625535959722), (625535959724, 625535959725), (626901229395, 626901229396), (626901229398, 1252437189117), (1252437189119, 1252437189120)]
private def V_n13r29 : PLift (RootOK F_n13r29 I_n13r29 = true) := ⟨by decide +kernel⟩
private def c_n13w55 : PLift ((go 2 F_n13r29 (pp F_n13r29) (ps F_n13r29) 349 0 I_n13r29 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n28 : Ext F_n13r29 349 0 2 :=
  (runD V_n13r29.down c_n13w55.down (by decide) (by decide))

private def F_n13r30 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (347, 2)]
private def I_n13r30 : List (ℕ × ℕ) := [(0, 1), (3, 217064576982012), (217064576982014, 217064576982015), (217534726600065, 217534726600066), (217534726600068, 434599303582077), (434599303582079, 434599303582080)]
private def V_n13r30 : PLift (RootOK F_n13r30 I_n13r30 = true) := ⟨by decide +kernel⟩
private def c_n13w56 : PLift ((go 2 F_n13r30 (pp F_n13r30) (ps F_n13r30) 349 0 I_n13r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n29 : Ext F_n13r30 349 0 2 :=
  (runD V_n13r30.down c_n13w56.down (by decide) (by decide))

private def F_n13r31 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (349, 1)]
private def I_n13r31 : List (ℕ × ℕ) := [(0, 1), (3, 629120611032), (629120611034, 629120611035), (630514492965, 630514492966), (630514492968, 1259635103997), (1259635103999, 1259635104000)]
private def V_n13r31 : PLift (RootOK F_n13r31 I_n13r31 = true) := ⟨by decide +kernel⟩
private def c_n13w57 : PLift ((go 2 F_n13r31 (pp F_n13r31) (ps F_n13r31) 351 0 I_n13r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n30 : Ext F_n13r31 351 0 2 :=
  (runD V_n13r31.down c_n13w57.down (by decide) (by decide))

private def F_n13r32 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (349, 2)]
private def I_n13r32 : List (ℕ × ℕ) := [(0, 1), (3, 219566692208652), (219566692208654, 219566692208655), (220049558044785, 220049558044786), (220049558044788, 439616250253437), (439616250253439, 439616250253440)]
private def V_n13r32 : PLift (RootOK F_n13r32 I_n13r32 = true) := ⟨by decide +kernel⟩
private def c_n13w58 : PLift ((go 2 F_n13r32 (pp F_n13r32) (ps F_n13r32) 351 0 I_n13r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n31 : Ext F_n13r32 351 0 2 :=
  (runD V_n13r32.down c_n13w58.down (by decide) (by decide))

private def c_n13w59 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 351 353 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r33 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (353, 1)]
private def I_n13r33 : List (ℕ × ℕ) := [(0, 1), (3, 636289913652), (636289913654, 636289913655), (637741020105, 637741020106), (637741020108, 1274030933757), (1274030933759, 1274030933760)]
private def V_n13r33 : PLift (RootOK F_n13r33 I_n13r33 = true) := ⟨by decide +kernel⟩
private def c_n13w60 : PLift ((go 2 F_n13r33 (pp F_n13r33) (ps F_n13r33) 355 0 I_n13r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n32 : Ext F_n13r33 355 0 2 :=
  (runD V_n13r33.down c_n13w60.down (by decide) (by decide))

private def F_n13r34 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (353, 2)]
private def I_n13r34 : List (ℕ × ℕ) := [(0, 1), (3, 224613938477652), (224613938477654, 224613938477655), (225122580097065, 225122580097066), (225122580097068, 449736518574717), (449736518574719, 449736518574720)]
private def V_n13r34 : PLift (RootOK F_n13r34 I_n13r34 = true) := ⟨by decide +kernel⟩
private def c_n13w61 : PLift ((go 2 F_n13r34 (pp F_n13r34) (ps F_n13r34) 355 0 I_n13r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n33 : Ext F_n13r34 355 0 2 :=
  (runD V_n13r34.down c_n13w61.down (by decide) (by decide))

private def c_n13w62 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 355 359 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r35 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (359, 1)]
private def I_n13r35 : List (ℕ × ℕ) := [(0, 1), (3, 647043867582), (647043867584, 647043867585), (648580810815, 648580810816), (648580810818, 1295624678397), (1295624678399, 1295624678400)]
private def V_n13r35 : PLift (RootOK F_n13r35 I_n13r35 = true) := ⟨by decide +kernel⟩
private def c_n13w63 : PLift ((go 2 F_n13r35 (pp F_n13r35) (ps F_n13r35) 361 0 I_n13r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n34 : Ext F_n13r35 361 0 2 :=
  (runD V_n13r35.down c_n13w63.down (by decide) (by decide))

private def F_n13r36 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (359, 2)]
private def I_n13r36 : List (ℕ × ℕ) := [(0, 1), (3, 232292347420452), (232292347420454, 232292347420455), (232840511082585, 232840511082586), (232840511082588, 465132858503037), (465132858503039, 465132858503040)]
private def V_n13r36 : PLift (RootOK F_n13r36 I_n13r36 = true) := ⟨by decide +kernel⟩
private def c_n13w64 : PLift ((go 2 F_n13r36 (pp F_n13r36) (ps F_n13r36) 361 0 I_n13r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n35 : Ext F_n13r36 361 0 2 :=
  (runD V_n13r36.down c_n13w64.down (by decide) (by decide))

private def c_n13w65 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 361 367 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r37 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (367, 1)]
private def I_n13r37 : List (ℕ × ℕ) := [(0, 1), (3, 661382472822), (661382472824, 661382472825), (663033865095, 663033865096), (663033865098, 1324416337917), (1324416337919, 1324416337920)]
private def V_n13r37 : PLift (RootOK F_n13r37 I_n13r37 = true) := ⟨by decide +kernel⟩
private def c_n13w66 : PLift ((go 2 F_n13r37 (pp F_n13r37) (ps F_n13r37) 369 0 I_n13r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n36 : Ext F_n13r37 369 0 2 :=
  (runD V_n13r37.down c_n13w66.down (by decide) (by decide))

private def F_n13r38 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (367, 2)]
private def I_n13r38 : List (ℕ × ℕ) := [(0, 1), (3, 242730966484212), (242730966484214, 242730966484215), (243333428489865, 243333428489866), (243333428489868, 486064394974077), (486064394974079, 486064394974080)]
private def V_n13r38 : PLift (RootOK F_n13r38 I_n13r38 = true) := ⟨by decide +kernel⟩
private def c_n13w67 : PLift ((go 2 F_n13r38 (pp F_n13r38) (ps F_n13r38) 369 0 I_n13r38 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n37 : Ext F_n13r38 369 0 2 :=
  (runD V_n13r38.down c_n13w67.down (by decide) (by decide))

private def c_n13w68 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 369 373 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r39 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (373, 1)]
private def I_n13r39 : List (ℕ × ℕ) := [(0, 1), (3, 672136426752), (672136426754, 672136426755), (673873655805, 673873655806), (673873655808, 1346010082557), (1346010082559, 1346010082560)]
private def V_n13r39 : PLift (RootOK F_n13r39 I_n13r39 = true) := ⟨by decide +kernel⟩
private def c_n13w69 : PLift ((go 2 F_n13r39 (pp F_n13r39) (ps F_n13r39) 375 0 I_n13r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n38 : Ext F_n13r39 375 0 2 :=
  (runD V_n13r39.down c_n13w69.down (by decide) (by decide))

private def F_n13r40 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (373, 2)]
private def I_n13r40 : List (ℕ × ℕ) := [(0, 1), (3, 250710486137052), (250710486137054, 250710486137055), (251354873615265, 251354873615266), (251354873615268, 502065359752317), (502065359752319, 502065359752320)]
private def V_n13r40 : PLift (RootOK F_n13r40 I_n13r40 = true) := ⟨by decide +kernel⟩
private def c_n13w70 : PLift ((go 2 F_n13r40 (pp F_n13r40) (ps F_n13r40) 375 0 I_n13r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n39 : Ext F_n13r40 375 0 2 :=
  (runD V_n13r40.down c_n13w70.down (by decide) (by decide))

private def c_n13w71 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 375 379 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r41 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (379, 1)]
private def I_n13r41 : List (ℕ × ℕ) := [(0, 1), (3, 682890380682), (682890380684, 682890380685), (684713446515, 684713446516), (684713446518, 1367603827197), (1367603827199, 1367603827200)]
private def V_n13r41 : PLift (RootOK F_n13r41 I_n13r41 = true) := ⟨by decide +kernel⟩
private def c_n13w72 : PLift ((go 2 F_n13r41 (pp F_n13r41) (ps F_n13r41) 381 0 I_n13r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n40 : Ext F_n13r41 381 0 2 :=
  (runD V_n13r41.down c_n13w72.down (by decide) (by decide))

private def F_n13r42 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (379, 2)]
private def I_n13r42 : List (ℕ × ℕ) := [(0, 1), (3, 258819053237052), (258819053237054, 258819053237055), (259506396229185, 259506396229186), (259506396229188, 518325449466237), (518325449466239, 518325449466240)]
private def V_n13r42 : PLift (RootOK F_n13r42 I_n13r42 = true) := ⟨by decide +kernel⟩
private def c_n13w73 : PLift ((go 2 F_n13r42 (pp F_n13r42) (ps F_n13r42) 381 0 I_n13r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n41 : Ext F_n13r42 381 0 2 :=
  (runD V_n13r42.down c_n13w73.down (by decide) (by decide))

private def c_n13w74 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 381 383 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r43 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (383, 1)]
private def I_n13r43 : List (ℕ × ℕ) := [(0, 1), (3, 690059683302), (690059683304, 690059683305), (691939973655, 691939973656), (691939973658, 1381999656957), (1381999656959, 1381999656960)]
private def V_n13r43 : PLift (RootOK F_n13r43 I_n13r43 = true) := ⟨by decide +kernel⟩
private def c_n13w75 : PLift ((go 2 F_n13r43 (pp F_n13r43) (ps F_n13r43) 385 0 I_n13r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n42 : Ext F_n13r43 385 0 2 :=
  (runD V_n13r43.down c_n13w75.down (by decide) (by decide))

private def F_n13r44 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (383, 2)]
private def I_n13r44 : List (ℕ × ℕ) := [(0, 1), (3, 264296457663252), (264296457663254, 264296457663255), (265013009909865, 265013009909866), (265013009909868, 529309467573117), (529309467573119, 529309467573120)]
private def V_n13r44 : PLift (RootOK F_n13r44 I_n13r44 = true) := ⟨by decide +kernel⟩
private def c_n13w76 : PLift ((go 2 F_n13r44 (pp F_n13r44) (ps F_n13r44) 385 0 I_n13r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n43 : Ext F_n13r44 385 0 2 :=
  (runD V_n13r44.down c_n13w76.down (by decide) (by decide))

private def c_n13w77 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 385 389 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r45 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (389, 1)]
private def I_n13r45 : List (ℕ × ℕ) := [(0, 1), (3, 700813637232), (700813637234, 700813637235), (702779764365, 702779764366), (702779764368, 1403593401597), (1403593401599, 1403593401600)]
private def V_n13r45 : PLift (RootOK F_n13r45 I_n13r45 = true) := ⟨by decide +kernel⟩
private def c_n13w78 : PLift ((go 2 F_n13r45 (pp F_n13r45) (ps F_n13r45) 391 0 I_n13r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n44 : Ext F_n13r45 391 0 2 :=
  (runD V_n13r45.down c_n13w78.down (by decide) (by decide))

private def F_n13r46 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (389, 2)]
private def I_n13r46 : List (ℕ × ℕ) := [(0, 1), (3, 272620103841852), (272620103841854, 272620103841855), (273381328337985, 273381328337986), (273381328337988, 546001432179837), (546001432179839, 546001432179840)]
private def V_n13r46 : PLift (RootOK F_n13r46 I_n13r46 = true) := ⟨by decide +kernel⟩
private def c_n13w79 : PLift ((go 2 F_n13r46 (pp F_n13r46) (ps F_n13r46) 391 0 I_n13r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n45 : Ext F_n13r46 391 0 2 :=
  (runD V_n13r46.down c_n13w79.down (by decide) (by decide))

private def c_n13w80 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 391 397 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r47 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (397, 1)]
private def I_n13r47 : List (ℕ × ℕ) := [(0, 1), (3, 715152242472), (715152242474, 715152242475), (717232818645, 717232818646), (717232818648, 1432385061117), (1432385061119, 1432385061120)]
private def V_n13r47 : PLift (RootOK F_n13r47 I_n13r47 = true) := ⟨by decide +kernel⟩
private def c_n13w81 : PLift ((go 2 F_n13r47 (pp F_n13r47) (ps F_n13r47) 399 0 I_n13r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n46 : Ext F_n13r47 399 0 2 :=
  (runD V_n13r47.down c_n13w81.down (by decide) (by decide))

private def F_n13r48 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (397, 2)]
private def I_n13r48 : List (ℕ × ℕ) := [(0, 1), (3, 283919039220012), (283919039220014, 283919039220015), (284741429002065, 284741429002066), (284741429002068, 568660468222077), (568660468222079, 568660468222080)]
private def V_n13r48 : PLift (RootOK F_n13r48 I_n13r48 = true) := ⟨by decide +kernel⟩
private def c_n13w82 : PLift ((go 2 F_n13r48 (pp F_n13r48) (ps F_n13r48) 399 0 I_n13r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n47 : Ext F_n13r48 399 0 2 :=
  (runD V_n13r48.down c_n13w82.down (by decide) (by decide))

private def c_n13w83 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 399 401 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r49 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (401, 1)]
private def I_n13r49 : List (ℕ × ℕ) := [(0, 1), (3, 722321545092), (722321545094, 722321545095), (724459345785, 724459345786), (724459345788, 1446780890877), (1446780890879, 1446780890880)]
private def V_n13r49 : PLift (RootOK F_n13r49 I_n13r49 = true) := ⟨by decide +kernel⟩
private def c_n13w84 : PLift ((go 2 F_n13r49 (pp F_n13r49) (ps F_n13r49) 403 0 I_n13r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n48 : Ext F_n13r49 403 0 2 :=
  (runD V_n13r49.down c_n13w84.down (by decide) (by decide))

private def F_n13r50 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (401, 2)]
private def I_n13r50 : List (ℕ × ℕ) := [(0, 1), (3, 289654538540532), (289654538540534, 289654538540535), (290508197659785, 290508197659786), (290508197659788, 580162736200317), (580162736200319, 580162736200320)]
private def V_n13r50 : PLift (RootOK F_n13r50 I_n13r50 = true) := ⟨by decide +kernel⟩
private def c_n13w85 : PLift ((go 2 F_n13r50 (pp F_n13r50) (ps F_n13r50) 403 0 I_n13r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n49 : Ext F_n13r50 403 0 2 :=
  (runD V_n13r50.down c_n13w85.down (by decide) (by decide))

private def c_n13w86 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 403 409 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r51 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (409, 1)]
private def I_n13r51 : List (ℕ × ℕ) := [(0, 1), (3, 736660150332), (736660150334, 736660150335), (738912400065, 738912400066), (738912400068, 1475572550397), (1475572550399, 1475572550400)]
private def V_n13r51 : PLift (RootOK F_n13r51 I_n13r51 = true) := ⟨by decide +kernel⟩
private def c_n13w87 : PLift ((go 2 F_n13r51 (pp F_n13r51) (ps F_n13r51) 411 0 I_n13r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n50 : Ext F_n13r51 411 0 2 :=
  (runD V_n13r51.down c_n13w87.down (by decide) (by decide))

private def F_n13r52 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (409, 2)]
private def I_n13r52 : List (ℕ × ℕ) := [(0, 1), (3, 301297600444452), (301297600444454, 301297600444455), (302215171626585, 302215171626586), (302215171626588, 603512772071037), (603512772071039, 603512772071040)]
private def V_n13r52 : PLift (RootOK F_n13r52 I_n13r52 = true) := ⟨by decide +kernel⟩
private def c_n13w88 : PLift ((go 2 F_n13r52 (pp F_n13r52) (ps F_n13r52) 411 0 I_n13r52 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n51 : Ext F_n13r52 411 0 2 :=
  (runD V_n13r52.down c_n13w88.down (by decide) (by decide))

private def c_n13w89 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 411 419 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r53 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (419, 1)]
private def I_n13r53 : List (ℕ × ℕ) := [(0, 1), (3, 754583406882), (754583406884, 754583406885), (756978717915, 756978717916), (756978717918, 1511562124797), (1511562124799, 1511562124800)]
private def V_n13r53 : PLift (RootOK F_n13r53 I_n13r53 = true) := ⟨by decide +kernel⟩
private def c_n13w90 : PLift ((go 2 F_n13r53 (pp F_n13r53) (ps F_n13r53) 421 0 I_n13r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n52 : Ext F_n13r53 421 0 2 :=
  (runD V_n13r53.down c_n13w90.down (by decide) (by decide))

private def F_n13r54 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (419, 2)]
private def I_n13r54 : List (ℕ × ℕ) := [(0, 1), (3, 316174046442252), (316174046442254, 316174046442255), (317174082806385, 317174082806386), (317174082806388, 633348129248637), (633348129248639, 633348129248640)]
private def V_n13r54 : PLift (RootOK F_n13r54 I_n13r54 = true) := ⟨by decide +kernel⟩
private def c_n13w91 : PLift ((go 2 F_n13r54 (pp F_n13r54) (ps F_n13r54) 421 0 I_n13r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n53 : Ext F_n13r54 421 0 2 :=
  (runD V_n13r54.down c_n13w91.down (by decide) (by decide))

private def F_n13r55 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (421, 1)]
private def I_n13r55 : List (ℕ × ℕ) := [(0, 1), (3, 758168058192), (758168058194, 758168058195), (760591981485, 760591981486), (760591981488, 1518760039677), (1518760039679, 1518760039680)]
private def V_n13r55 : PLift (RootOK F_n13r55 I_n13r55 = true) := ⟨by decide +kernel⟩
private def c_n13w92 : PLift ((go 2 F_n13r55 (pp F_n13r55) (ps F_n13r55) 423 0 I_n13r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n54 : Ext F_n13r55 423 0 2 :=
  (runD V_n13r55.down c_n13w92.down (by decide) (by decide))

private def F_n13r56 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (421, 2)]
private def I_n13r56 : List (ℕ × ℕ) := [(0, 1), (3, 319192351457532), (319192351457534, 319192351457535), (320209224205185, 320209224205186), (320209224205188, 639401575662717), (639401575662719, 639401575662720)]
private def V_n13r56 : PLift (RootOK F_n13r56 I_n13r56 = true) := ⟨by decide +kernel⟩
private def c_n13w93 : PLift ((go 2 F_n13r56 (pp F_n13r56) (ps F_n13r56) 423 0 I_n13r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n55 : Ext F_n13r56 423 0 2 :=
  (runD V_n13r56.down c_n13w93.down (by decide) (by decide))

private def c_n13w94 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 423 431 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r57 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (431, 1)]
private def I_n13r57 : List (ℕ × ℕ) := [(0, 1), (3, 776091314742), (776091314744, 776091314745), (778658299335, 778658299336), (778658299338, 1554749614077), (1554749614079, 1554749614080)]
private def V_n13r57 : PLift (RootOK F_n13r57 I_n13r57 = true) := ⟨by decide +kernel⟩
private def c_n13w95 : PLift ((go 2 F_n13r57 (pp F_n13r57) (ps F_n13r57) 433 0 I_n13r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n56 : Ext F_n13r57 433 0 2 :=
  (runD V_n13r57.down c_n13w95.down (by decide) (by decide))

private def F_n13r58 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (431, 2)]
private def I_n13r58 : List (ℕ × ℕ) := [(0, 1), (3, 334498955612532), (334498955612534, 334498955612535), (335601727013385, 335601727013386), (335601727013388, 670100682625917), (670100682625919, 670100682625920)]
private def V_n13r58 : PLift (RootOK F_n13r58 I_n13r58 = true) := ⟨by decide +kernel⟩
private def c_n13w96 : PLift ((go 2 F_n13r58 (pp F_n13r58) (ps F_n13r58) 433 0 I_n13r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n57 : Ext F_n13r58 433 0 2 :=
  (runD V_n13r58.down c_n13w96.down (by decide) (by decide))

private def F_n13r59 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (433, 1)]
private def I_n13r59 : List (ℕ × ℕ) := [(0, 1), (3, 779675966052), (779675966054, 779675966055), (782271562905, 782271562906), (782271562908, 1561947528957), (1561947528959, 1561947528960)]
private def V_n13r59 : PLift (RootOK F_n13r59 I_n13r59 = true) := ⟨by decide +kernel⟩
private def c_n13w97 : PLift ((go 2 F_n13r59 (pp F_n13r59) (ps F_n13r59) 435 0 I_n13r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n58 : Ext F_n13r59 435 0 2 :=
  (runD V_n13r59.down c_n13w97.down (by decide) (by decide))

private def F_n13r60 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (433, 2)]
private def I_n13r60 : List (ℕ × ℕ) := [(0, 1), (3, 337603292259252), (337603292259254, 337603292259255), (338723586737865, 338723586737866), (338723586737868, 676326878997117), (676326878997119, 676326878997120)]
private def V_n13r60 : PLift (RootOK F_n13r60 I_n13r60 = true) := ⟨by decide +kernel⟩
private def c_n13w98 : PLift ((go 2 F_n13r60 (pp F_n13r60) (ps F_n13r60) 435 0 I_n13r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n59 : Ext F_n13r60 435 0 2 :=
  (runD V_n13r60.down c_n13w98.down (by decide) (by decide))

private def c_n13w99 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 435 439 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r61 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (439, 1)]
private def I_n13r61 : List (ℕ × ℕ) := [(0, 1), (3, 790429919982), (790429919984, 790429919985), (793111353615, 793111353616), (793111353618, 1583541273597), (1583541273599, 1583541273600)]
private def V_n13r61 : PLift (RootOK F_n13r61 I_n13r61 = true) := ⟨by decide +kernel⟩
private def c_n13w100 : PLift ((go 2 F_n13r61 (pp F_n13r61) (ps F_n13r61) 441 0 I_n13r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n60 : Ext F_n13r61 441 0 2 :=
  (runD V_n13r61.down c_n13w100.down (by decide) (by decide))

private def F_n13r62 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (439, 2)]
private def I_n13r62 : List (ℕ × ℕ) := [(0, 1), (3, 347002333830852), (347002333830854, 347002333830855), (348175884236985, 348175884236986), (348175884236988, 695178218067837), (695178218067839, 695178218067840)]
private def V_n13r62 : PLift (RootOK F_n13r62 I_n13r62 = true) := ⟨by decide +kernel⟩
private def c_n13w101 : PLift ((go 2 F_n13r62 (pp F_n13r62) (ps F_n13r62) 441 0 I_n13r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n61 : Ext F_n13r62 441 0 2 :=
  (runD V_n13r62.down c_n13w101.down (by decide) (by decide))

private def c_n13w102 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 441 443 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r63 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (443, 1)]
private def I_n13r63 : List (ℕ × ℕ) := [(0, 1), (3, 797599222602), (797599222604, 797599222605), (800337880755, 800337880756), (800337880758, 1597937103357), (1597937103359, 1597937103360)]
private def V_n13r63 : PLift (RootOK F_n13r63 I_n13r63 = true) := ⟨by decide +kernel⟩
private def c_n13w103 : PLift ((go 2 F_n13r63 (pp F_n13r63) (ps F_n13r63) 445 0 I_n13r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n62 : Ext F_n13r63 445 0 2 :=
  (runD V_n13r63.down c_n13w103.down (by decide) (by decide))

private def F_n13r64 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (443, 2)]
private def I_n13r64 : List (ℕ × ℕ) := [(0, 1), (3, 353340054571452), (353340054571454, 353340054571455), (354549681174465, 354549681174466), (354549681174468, 707889735745917), (707889735745919, 707889735745920)]
private def V_n13r64 : PLift (RootOK F_n13r64 I_n13r64 = true) := ⟨by decide +kernel⟩
private def c_n13w104 : PLift ((go 2 F_n13r64 (pp F_n13r64) (ps F_n13r64) 445 0 I_n13r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n63 : Ext F_n13r64 445 0 2 :=
  (runD V_n13r64.down c_n13w104.down (by decide) (by decide))

private def c_n13w105 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 445 449 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r65 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (449, 1)]
private def I_n13r65 : List (ℕ × ℕ) := [(0, 1), (3, 808353176532), (808353176534, 808353176535), (811177671465, 811177671466), (811177671468, 1619530847997), (1619530847999, 1619530848000)]
private def V_n13r65 : PLift (RootOK F_n13r65 I_n13r65 = true) := ⟨by decide +kernel⟩
private def c_n13w106 : PLift ((go 2 F_n13r65 (pp F_n13r65) (ps F_n13r65) 451 0 I_n13r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n64 : Ext F_n13r65 451 0 2 :=
  (runD V_n13r65.down c_n13w106.down (by decide) (by decide))

private def F_n13r66 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (449, 2)]
private def I_n13r66 : List (ℕ × ℕ) := [(0, 1), (3, 362954175221652), (362954175221654, 362954175221655), (364218774487785, 364218774487786), (364218774487788, 727172949709437), (727172949709439, 727172949709440)]
private def V_n13r66 : PLift (RootOK F_n13r66 I_n13r66 = true) := ⟨by decide +kernel⟩
private def c_n13w107 : PLift ((go 2 F_n13r66 (pp F_n13r66) (ps F_n13r66) 451 0 I_n13r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n65 : Ext F_n13r66 451 0 2 :=
  (runD V_n13r66.down c_n13w107.down (by decide) (by decide))

private def c_n13w108 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 451 457 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r67 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (457, 1)]
private def I_n13r67 : List (ℕ × ℕ) := [(0, 1), (3, 822691781772), (822691781774, 822691781775), (825630725745, 825630725746), (825630725748, 1648322507517), (1648322507519, 1648322507520)]
private def V_n13r67 : PLift (RootOK F_n13r67 I_n13r67 = true) := ⟨by decide +kernel⟩
private def c_n13w109 : PLift ((go 2 F_n13r67 (pp F_n13r67) (ps F_n13r67) 459 0 I_n13r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n66 : Ext F_n13r67 459 0 2 :=
  (runD V_n13r67.down c_n13w109.down (by decide) (by decide))

private def F_n13r68 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (457, 2)]
private def I_n13r68 : List (ℕ × ℕ) := [(0, 1), (3, 375973743228612), (375973743228614, 375973743228615), (377313241665465, 377313241665466), (377313241665468, 753286984894077), (753286984894079, 753286984894080)]
private def V_n13r68 : PLift (RootOK F_n13r68 I_n13r68 = true) := ⟨by decide +kernel⟩
private def c_n13w110 : PLift ((go 2 F_n13r68 (pp F_n13r68) (ps F_n13r68) 459 0 I_n13r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n67 : Ext F_n13r68 459 0 2 :=
  (runD V_n13r68.down c_n13w110.down (by decide) (by decide))

private def c_n13w111 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 459 461 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r69 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (461, 1)]
private def I_n13r69 : List (ℕ × ℕ) := [(0, 1), (3, 829861084392), (829861084394, 829861084395), (832857252885, 832857252886), (832857252888, 1662718337277), (1662718337279, 1662718337280)]
private def V_n13r69 : PLift (RootOK F_n13r69 I_n13r69 = true) := ⟨by decide +kernel⟩
private def c_n13w112 : PLift ((go 2 F_n13r69 (pp F_n13r69) (ps F_n13r69) 463 0 I_n13r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n68 : Ext F_n13r69 463 0 2 :=
  (runD V_n13r69.down c_n13w112.down (by decide) (by decide))

private def F_n13r70 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (461, 2)]
private def I_n13r70 : List (ℕ × ℕ) := [(0, 1), (3, 382569558863532), (382569558863534, 382569558863535), (383947193579985, 383947193579986), (383947193579988, 766516752443517), (766516752443519, 766516752443520)]
private def V_n13r70 : PLift (RootOK F_n13r70 I_n13r70 = true) := ⟨by decide +kernel⟩
private def c_n13w113 : PLift ((go 2 F_n13r70 (pp F_n13r70) (ps F_n13r70) 463 0 I_n13r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n69 : Ext F_n13r70 463 0 2 :=
  (runD V_n13r70.down c_n13w113.down (by decide) (by decide))

private def F_n13r71 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (463, 1)]
private def I_n13r71 : List (ℕ × ℕ) := [(0, 1), (3, 833445735702), (833445735704, 833445735705), (836470516455, 836470516456), (836470516458, 1669916252157), (1669916252159, 1669916252160)]
private def V_n13r71 : PLift (RootOK F_n13r71 I_n13r71 = true) := ⟨by decide +kernel⟩
private def c_n13w114 : PLift ((go 2 F_n13r71 (pp F_n13r71) (ps F_n13r71) 465 0 I_n13r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n70 : Ext F_n13r71 465 0 2 :=
  (runD V_n13r71.down c_n13w114.down (by decide) (by decide))

private def F_n13r72 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (463, 2)]
private def I_n13r72 : List (ℕ × ℕ) := [(0, 1), (3, 385888974588852), (385888974588854, 385888974588855), (387285849118665, 387285849118666), (387285849118668, 773174823707517), (773174823707519, 773174823707520)]
private def V_n13r72 : PLift (RootOK F_n13r72 I_n13r72 = true) := ⟨by decide +kernel⟩
private def c_n13w115 : PLift ((go 2 F_n13r72 (pp F_n13r72) (ps F_n13r72) 465 0 I_n13r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n71 : Ext F_n13r72 465 0 2 :=
  (runD V_n13r72.down c_n13w115.down (by decide) (by decide))

private def c_n13w116 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 465 467 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r73 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (467, 1)]
private def I_n13r73 : List (ℕ × ℕ) := [(0, 1), (3, 840615038322), (840615038324, 840615038325), (843697043595, 843697043596), (843697043598, 1684312081917), (1684312081919, 1684312081920)]
private def V_n13r73 : PLift (RootOK F_n13r73 I_n13r73 = true) := ⟨by decide +kernel⟩
private def c_n13w117 : PLift ((go 2 F_n13r73 (pp F_n13r73) (ps F_n13r73) 469 0 I_n13r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n72 : Ext F_n13r73 469 0 2 :=
  (runD V_n13r73.down c_n13w117.down (by decide) (by decide))

private def F_n13r74 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (467, 2)]
private def I_n13r74 : List (ℕ × ℕ) := [(0, 1), (3, 392570821855212), (392570821855214, 392570821855215), (394006519358865, 394006519358866), (394006519358868, 786577341214077), (786577341214079, 786577341214080)]
private def V_n13r74 : PLift (RootOK F_n13r74 I_n13r74 = true) := ⟨by decide +kernel⟩
private def c_n13w118 : PLift ((go 2 F_n13r74 (pp F_n13r74) (ps F_n13r74) 469 0 I_n13r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n73 : Ext F_n13r74 469 0 2 :=
  (runD V_n13r74.down c_n13w118.down (by decide) (by decide))

private def c_n13w119 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 469 479 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r75 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (479, 1)]
private def I_n13r75 : List (ℕ × ℕ) := [(0, 1), (3, 862122946182), (862122946184, 862122946185), (865376625015, 865376625016), (865376625018, 1727499571197), (1727499571199, 1727499571200)]
private def V_n13r75 : PLift (RootOK F_n13r75 I_n13r75 = true) := ⟨by decide +kernel⟩
private def c_n13w120 : PLift ((go 2 F_n13r75 (pp F_n13r75) (ps F_n13r75) 481 0 I_n13r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n74 : Ext F_n13r75 481 0 2 :=
  (runD V_n13r75.down c_n13w120.down (by decide) (by decide))

private def F_n13r76 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (479, 2)]
private def I_n13r76 : List (ℕ × ℕ) := [(0, 1), (3, 412960490180052), (412960490180054, 412960490180055), (414515403382185, 414515403382186), (414515403382188, 827475893562237), (827475893562239, 827475893562240)]
private def V_n13r76 : PLift (RootOK F_n13r76 I_n13r76 = true) := ⟨by decide +kernel⟩
private def c_n13w121 : PLift ((go 2 F_n13r76 (pp F_n13r76) (ps F_n13r76) 481 0 I_n13r76 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n75 : Ext F_n13r76 481 0 2 :=
  (runD V_n13r76.down c_n13w121.down (by decide) (by decide))

private def c_n13w122 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 481 487 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r77 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (487, 1)]
private def I_n13r77 : List (ℕ × ℕ) := [(0, 1), (3, 876461551422), (876461551424, 876461551425), (879829679295, 879829679296), (879829679298, 1756291230717), (1756291230719, 1756291230720)]
private def V_n13r77 : PLift (RootOK F_n13r77 I_n13r77 = true) := ⟨by decide +kernel⟩
private def c_n13w123 : PLift ((go 2 F_n13r77 (pp F_n13r77) (ps F_n13r77) 489 0 I_n13r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n76 : Ext F_n13r77 489 0 2 :=
  (runD V_n13r77.down c_n13w123.down (by decide) (by decide))

private def F_n13r78 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (487, 2)]
private def I_n13r78 : List (ℕ × ℕ) := [(0, 1), (3, 426840374501412), (426840374501414, 426840374501415), (428477053816665, 428477053816666), (428477053816668, 855317428318077), (855317428318079, 855317428318080)]
private def V_n13r78 : PLift (RootOK F_n13r78 I_n13r78 = true) := ⟨by decide +kernel⟩
private def c_n13w124 : PLift ((go 2 F_n13r78 (pp F_n13r78) (ps F_n13r78) 489 0 I_n13r78 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n77 : Ext F_n13r78 489 0 2 :=
  (runD V_n13r78.down c_n13w124.down (by decide) (by decide))

private def c_n13w125 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 489 491 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r79 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (491, 1)]
private def I_n13r79 : List (ℕ × ℕ) := [(0, 1), (3, 883630854042), (883630854044, 883630854045), (887056206435, 887056206436), (887056206438, 1770687060477), (1770687060479, 1770687060480)]
private def V_n13r79 : PLift (RootOK F_n13r79 I_n13r79 = true) := ⟨by decide +kernel⟩
private def c_n13w126 : PLift ((go 2 F_n13r79 (pp F_n13r79) (ps F_n13r79) 493 0 I_n13r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n78 : Ext F_n13r79 493 0 2 :=
  (runD V_n13r79.down c_n13w126.down (by decide) (by decide))

private def F_n13r80 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (491, 2)]
private def I_n13r80 : List (ℕ × ℕ) := [(0, 1), (3, 433866348293532), (433866348293534, 433866348293535), (435544597359585, 435544597359586), (435544597359588, 869410945653117), (869410945653119, 869410945653120)]
private def V_n13r80 : PLift (RootOK F_n13r80 I_n13r80 = true) := ⟨by decide +kernel⟩
private def c_n13w127 : PLift ((go 2 F_n13r80 (pp F_n13r80) (ps F_n13r80) 493 0 I_n13r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n79 : Ext F_n13r80 493 0 2 :=
  (runD V_n13r80.down c_n13w127.down (by decide) (by decide))

private def c_n13w128 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 493 499 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r81 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (499, 1)]
private def I_n13r81 : List (ℕ × ℕ) := [(0, 1), (3, 897969459282), (897969459284, 897969459285), (901509260715, 901509260716), (901509260718, 1799478719997), (1799478719999, 1799478720000)]
private def V_n13r81 : PLift (RootOK F_n13r81 I_n13r81 = true) := ⟨by decide +kernel⟩
private def c_n13w129 : PLift ((go 2 F_n13r81 (pp F_n13r81) (ps F_n13r81) 501 0 I_n13r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n80 : Ext F_n13r81 501 0 2 :=
  (runD V_n13r81.down c_n13w129.down (by decide) (by decide))

private def F_n13r82 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (499, 2)]
private def I_n13r82 : List (ℕ × ℕ) := [(0, 1), (3, 448090359140652), (448090359140654, 448090359140655), (449853121096785, 449853121096786), (449853121096788, 897943480237437), (897943480237439, 897943480237440)]
private def V_n13r82 : PLift (RootOK F_n13r82 I_n13r82 = true) := ⟨by decide +kernel⟩
private def c_n13w130 : PLift ((go 2 F_n13r82 (pp F_n13r82) (ps F_n13r82) 501 0 I_n13r82 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n81 : Ext F_n13r82 501 0 2 :=
  (runD V_n13r82.down c_n13w130.down (by decide) (by decide))

private def c_n13w131 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 501 503 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r83 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (503, 1)]
private def I_n13r83 : List (ℕ × ℕ) := [(0, 1), (3, 905138761902), (905138761904, 905138761905), (908735787855, 908735787856), (908735787858, 1813874549757), (1813874549759, 1813874549760)]
private def V_n13r83 : PLift (RootOK F_n13r83 I_n13r83 = true) := ⟨by decide +kernel⟩
private def c_n13w132 : PLift ((go 2 F_n13r83 (pp F_n13r83) (ps F_n13r83) 505 0 I_n13r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n82 : Ext F_n13r83 505 0 2 :=
  (runD V_n13r83.down c_n13w132.down (by decide) (by decide))

private def F_n13r84 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (503, 2)]
private def I_n13r84 : List (ℕ × ℕ) := [(0, 1), (3, 455288396195652), (455288396195654, 455288396195655), (457094101291065, 457094101291066), (457094101291068, 912382497486717), (912382497486719, 912382497486720)]
private def V_n13r84 : PLift (RootOK F_n13r84 I_n13r84 = true) := ⟨by decide +kernel⟩
private def c_n13w133 : PLift ((go 2 F_n13r84 (pp F_n13r84) (ps F_n13r84) 505 0 I_n13r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n83 : Ext F_n13r84 505 0 2 :=
  (runD V_n13r84.down c_n13w133.down (by decide) (by decide))

private def c_n13w134 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 505 509 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r85 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (509, 1)]
private def I_n13r85 : List (ℕ × ℕ) := [(0, 1), (3, 915892715832), (915892715834, 915892715835), (919575578565, 919575578566), (919575578568, 1835468294397), (1835468294399, 1835468294400)]
private def V_n13r85 : PLift (RootOK F_n13r85 I_n13r85 = true) := ⟨by decide +kernel⟩
private def c_n13w135 : PLift ((go 2 F_n13r85 (pp F_n13r85) (ps F_n13r85) 511 0 I_n13r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n84 : Ext F_n13r85 511 0 2 :=
  (runD V_n13r85.down c_n13w135.down (by decide) (by decide))

private def F_n13r86 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (509, 2)]
private def I_n13r86 : List (ℕ × ℕ) := [(0, 1), (3, 466192991317452), (466192991317454, 466192991317455), (468063969489585, 468063969489586), (468063969489588, 934256960807037), (934256960807039, 934256960807040)]
private def V_n13r86 : PLift (RootOK F_n13r86 I_n13r86 = true) := ⟨by decide +kernel⟩
private def c_n13w136 : PLift ((go 2 F_n13r86 (pp F_n13r86) (ps F_n13r86) 511 0 I_n13r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n85 : Ext F_n13r86 511 0 2 :=
  (runD V_n13r86.down c_n13w136.down (by decide) (by decide))

private def c_n13w137 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 511 521 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r87 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (521, 1)]
private def I_n13r87 : List (ℕ × ℕ) := [(0, 1), (3, 937400623692), (937400623694, 937400623695), (941255159985, 941255159986), (941255159988, 1878655783677), (1878655783679, 1878655783680)]
private def V_n13r87 : PLift (RootOK F_n13r87 I_n13r87 = true) := ⟨by decide +kernel⟩
private def c_n13w138 : PLift ((go 2 F_n13r87 (pp F_n13r87) (ps F_n13r87) 523 0 I_n13r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n86 : Ext F_n13r87 523 0 2 :=
  (runD V_n13r87.down c_n13w138.down (by decide) (by decide))

private def F_n13r88 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (521, 2)]
private def I_n13r88 : List (ℕ × ℕ) := [(0, 1), (3, 488389323902532), (488389323902534, 488389323902535), (490393938352185, 490393938352186), (490393938352188, 978783262254717), (978783262254719, 978783262254720)]
private def V_n13r88 : PLift (RootOK F_n13r88 I_n13r88 = true) := ⟨by decide +kernel⟩
private def c_n13w139 : PLift ((go 2 F_n13r88 (pp F_n13r88) (ps F_n13r88) 523 0 I_n13r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n87 : Ext F_n13r88 523 0 2 :=
  (runD V_n13r88.down c_n13w139.down (by decide) (by decide))

private def F_n13r89 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (523, 1)]
private def I_n13r89 : List (ℕ × ℕ) := [(0, 1), (3, 940985275002), (940985275004, 940985275005), (944868423555, 944868423556), (944868423558, 1885853698557), (1885853698559, 1885853698560)]
private def V_n13r89 : PLift (RootOK F_n13r89 I_n13r89 = true) := ⟨by decide +kernel⟩
private def c_n13w140 : PLift ((go 2 F_n13r89 (pp F_n13r89) (ps F_n13r89) 525 0 I_n13r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n88 : Ext F_n13r89 525 0 2 :=
  (runD V_n13r89.down c_n13w140.down (by decide) (by decide))

private def F_n13r90 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (523, 2)]
private def I_n13r90 : List (ℕ × ℕ) := [(0, 1), (3, 492138897785052), (492138897785054, 492138897785055), (494166185519265, 494166185519266), (494166185519268, 986305083304317), (986305083304319, 986305083304320)]
private def V_n13r90 : PLift (RootOK F_n13r90 I_n13r90 = true) := ⟨by decide +kernel⟩
private def c_n13w141 : PLift ((go 2 F_n13r90 (pp F_n13r90) (ps F_n13r90) 525 0 I_n13r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n89 : Ext F_n13r90 525 0 2 :=
  (runD V_n13r90.down c_n13w141.down (by decide) (by decide))

private def c_n13w142 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 525 541 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r91 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (541, 1)]
private def I_n13r91 : List (ℕ × ℕ) := [(0, 1), (3, 973247136792), (973247136794, 973247136795), (977387795685, 977387795686), (977387795688, 1950634932477), (1950634932479, 1950634932480)]
private def V_n13r91 : PLift (RootOK F_n13r91 I_n13r91 = true) := ⟨by decide +kernel⟩
private def c_n13w143 : PLift ((go 2 F_n13r91 (pp F_n13r91) (ps F_n13r91) 543 0 I_n13r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n90 : Ext F_n13r91 543 0 2 :=
  (runD V_n13r91.down c_n13w143.down (by decide) (by decide))

private def F_n13r92 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (541, 2)]
private def I_n13r92 : List (ℕ × ℕ) := [(0, 1), (3, 526530299963532), (526530299963534, 526530299963535), (528766797465585, 528766797465586), (528766797465588, 1055297097429117), (1055297097429119, 1055297097429120)]
private def V_n13r92 : PLift (RootOK F_n13r92 I_n13r92 = true) := ⟨by decide +kernel⟩
private def c_n13w144 : PLift ((go 2 F_n13r92 (pp F_n13r92) (ps F_n13r92) 543 0 I_n13r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n91 : Ext F_n13r92 543 0 2 :=
  (runD V_n13r92.down c_n13w144.down (by decide) (by decide))

private def c_n13w145 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 543 547 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r93 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (547, 1)]
private def I_n13r93 : List (ℕ × ℕ) := [(0, 1), (3, 984001090722), (984001090724, 984001090725), (988227586395, 988227586396), (988227586398, 1972228677117), (1972228677119, 1972228677120)]
private def V_n13r93 : PLift (RootOK F_n13r93 I_n13r93 = true) := ⟨by decide +kernel⟩
private def c_n13w146 : PLift ((go 2 F_n13r93 (pp F_n13r93) (ps F_n13r93) 549 0 I_n13r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n92 : Ext F_n13r93 549 0 2 :=
  (runD V_n13r93.down c_n13w146.down (by decide) (by decide))

private def F_n13r94 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (547, 2)]
private def I_n13r94 : List (ℕ × ℕ) := [(0, 1), (3, 538252195584012), (538252195584014, 538252195584015), (540560489758065, 540560489758066), (540560489758068, 1078812685342077), (1078812685342079, 1078812685342080)]
private def V_n13r94 : PLift (RootOK F_n13r94 I_n13r94 = true) := ⟨by decide +kernel⟩
private def c_n13w147 : PLift ((go 2 F_n13r94 (pp F_n13r94) (ps F_n13r94) 549 0 I_n13r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n93 : Ext F_n13r94 549 0 2 :=
  (runD V_n13r94.down c_n13w147.down (by decide) (by decide))

private def c_n13w148 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 549 557 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r95 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (557, 1)]
private def I_n13r95 : List (ℕ × ℕ) := [(0, 1), (3, 1001924347272), (1001924347274, 1001924347275), (1006293904245, 1006293904246), (1006293904248, 2008218251517), (2008218251519, 2008218251520)]
private def V_n13r95 : PLift (RootOK F_n13r95 I_n13r95 = true) := ⟨by decide +kernel⟩
private def c_n13w149 : PLift ((go 2 F_n13r95 (pp F_n13r95) (ps F_n13r95) 559 0 I_n13r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n94 : Ext F_n13r95 559 0 2 :=
  (runD V_n13r95.down c_n13w149.down (by decide) (by decide))

private def F_n13r96 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (557, 2)]
private def I_n13r96 : List (ℕ × ℕ) := [(0, 1), (3, 558075460389612), (558075460389614, 558075460389615), (560505704664465, 560505704664466), (560505704664468, 1118581165054077), (1118581165054079, 1118581165054080)]
private def V_n13r96 : PLift (RootOK F_n13r96 I_n13r96 = true) := ⟨by decide +kernel⟩
private def c_n13w150 : PLift ((go 2 F_n13r96 (pp F_n13r96) (ps F_n13r96) 559 0 I_n13r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n95 : Ext F_n13r96 559 0 2 :=
  (runD V_n13r96.down c_n13w150.down (by decide) (by decide))

private def c_n13w151 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 559 563 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r97 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (563, 1)]
private def I_n13r97 : List (ℕ × ℕ) := [(0, 1), (3, 1012678301202), (1012678301204, 1012678301205), (1017133694955, 1017133694956), (1017133694958, 2029811996157), (2029811996159, 2029811996160)]
private def V_n13r97 : PLift (RootOK F_n13r97 I_n13r97 = true) := ⟨by decide +kernel⟩
private def c_n13w152 : PLift ((go 2 F_n13r97 (pp F_n13r97) (ps F_n13r97) 565 0 I_n13r97 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n96 : Ext F_n13r97 565 0 2 :=
  (runD V_n13r97.down c_n13w152.down (by decide) (by decide))

private def F_n13r98 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (563, 2)]
private def I_n13r98 : List (ℕ × ℕ) := [(0, 1), (3, 570141482535852), (570141482535854, 570141482535855), (572646270259665, 572646270259666), (572646270259668, 1142787752795517), (1142787752795519, 1142787752795520)]
private def V_n13r98 : PLift (RootOK F_n13r98 I_n13r98 = true) := ⟨by decide +kernel⟩
private def c_n13w153 : PLift ((go 2 F_n13r98 (pp F_n13r98) (ps F_n13r98) 565 0 I_n13r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n97 : Ext F_n13r98 565 0 2 :=
  (runD V_n13r98.down c_n13w153.down (by decide) (by decide))

private def c_n13w154 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 565 569 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r99 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (569, 1)]
private def I_n13r99 : List (ℕ × ℕ) := [(0, 1), (3, 1023432255132), (1023432255134, 1023432255135), (1027973485665, 1027973485666), (1027973485668, 2051405740797), (2051405740799, 2051405740800)]
private def V_n13r99 : PLift (RootOK F_n13r99 I_n13r99 = true) := ⟨by decide +kernel⟩
private def c_n13w155 : PLift ((go 2 F_n13r99 (pp F_n13r99) (ps F_n13r99) 571 0 I_n13r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n98 : Ext F_n13r99 571 0 2 :=
  (runD V_n13r99.down c_n13w155.down (by decide) (by decide))

private def F_n13r100 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (569, 2)]
private def I_n13r100 : List (ℕ × ℕ) := [(0, 1), (3, 582336552129252), (582336552129254, 582336552129255), (584916913343385, 584916913343386), (584916913343388, 1167253465472637), (1167253465472639, 1167253465472640)]
private def V_n13r100 : PLift (RootOK F_n13r100 I_n13r100 = true) := ⟨by decide +kernel⟩
private def c_n13w156 : PLift ((go 2 F_n13r100 (pp F_n13r100) (ps F_n13r100) 571 0 I_n13r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n99 : Ext F_n13r100 571 0 2 :=
  (runD V_n13r100.down c_n13w156.down (by decide) (by decide))

private def F_n13r101 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (571, 1)]
private def I_n13r101 : List (ℕ × ℕ) := [(0, 1), (3, 1027016906442), (1027016906444, 1027016906445), (1031586749235, 1031586749236), (1031586749238, 2058603655677), (2058603655679, 2058603655680)]
private def V_n13r101 : PLift (RootOK F_n13r101 I_n13r101 = true) := ⟨by decide +kernel⟩
private def c_n13w157 : PLift ((go 2 F_n13r101 (pp F_n13r101) (ps F_n13r101) 573 0 I_n13r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n100 : Ext F_n13r101 573 0 2 :=
  (runD V_n13r101.down c_n13w157.down (by decide) (by decide))

private def F_n13r102 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (571, 2)]
private def I_n13r102 : List (ℕ × ℕ) := [(0, 1), (3, 586430252537532), (586430252537534, 586430252537535), (589036033813185, 589036033813186), (589036033813188, 1175466286350717), (1175466286350719, 1175466286350720)]
private def V_n13r102 : PLift (RootOK F_n13r102 I_n13r102 = true) := ⟨by decide +kernel⟩
private def c_n13w158 : PLift ((go 2 F_n13r102 (pp F_n13r102) (ps F_n13r102) 573 0 I_n13r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n101 : Ext F_n13r102 573 0 2 :=
  (runD V_n13r102.down c_n13w158.down (by decide) (by decide))

private def c_n13w159 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 573 577 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r103 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (577, 1)]
private def I_n13r103 : List (ℕ × ℕ) := [(0, 1), (3, 1037770860372), (1037770860374, 1037770860375), (1042426539945, 1042426539946), (1042426539948, 2080197400317), (2080197400319, 2080197400320)]
private def V_n13r103 : PLift (RootOK F_n13r103 I_n13r103 = true) := ⟨by decide +kernel⟩
private def c_n13w160 : PLift ((go 2 F_n13r103 (pp F_n13r103) (ps F_n13r103) 579 0 I_n13r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n102 : Ext F_n13r103 579 0 2 :=
  (runD V_n13r103.down c_n13w160.down (by decide) (by decide))

private def F_n13r104 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 3), (577, 2)]
private def I_n13r104 : List (ℕ × ℕ) := [(0, 1), (3, 598797385393812), (598797385393814, 598797385393815), (601480113548265, 601480113548266), (601480113548268, 1200277498942077), (1200277498942079, 1200277498942080)]
private def V_n13r104 : PLift (RootOK F_n13r104 I_n13r104 = true) := ⟨by decide +kernel⟩
private def c_n13w161 : PLift ((go 2 F_n13r104 (pp F_n13r104) (ps F_n13r104) 579 0 I_n13r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n103 : Ext F_n13r104 579 0 2 :=
  (runD V_n13r104.down c_n13w161.down (by decide) (by decide))

private def c_n13w162 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 579 593 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w163 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 593 599 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w164 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 599 601 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w165 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 601 607 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w166 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 607 613 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w167 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 613 617 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w168 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 617 619 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w169 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 619 631 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w170 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 631 641 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w171 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 641 643 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w172 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 643 647 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w173 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 647 653 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w174 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 653 661 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w175 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 661 677 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w176 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 677 691 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w177 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 691 727 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w178 : PLift ((go 3 F_n13r0 (pp F_n13r0) (ps F_n13r0) 727 0 I_n13r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n104 : Ext F_n13r0 181 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n13r0.down c_n13w0.down (by decide) (by decide)) (ext_split (ext_peel (p := 257) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n0, n13n1]) (by decide)) (runD V_n13r0.down c_n13w9.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 263) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n2, n13n3]) (by decide)) (runD V_n13r0.down c_n13w15.down (by decide) (by decide))) (ext_split (ext_peel (p := 269) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n4, n13n5]) (by decide)) (ext_peel (p := 271) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n6, n13n7]) (by decide))))) (ext_split (ext_split (runD V_n13r0.down c_n13w23.down (by decide) (by decide)) (ext_split (ext_peel (p := 277) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n8, n13n9]) (by decide)) (runD V_n13r0.down c_n13w27.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 281) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n10, n13n11]) (by decide)) (ext_peel (p := 283) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n12, n13n13]) (by decide))) (ext_split (runD V_n13r0.down c_n13w34.down (by decide) (by decide)) (ext_peel (p := 293) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n14, n13n15]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n13r0.down c_n13w37.down (by decide) (by decide)) (ext_split (ext_peel (p := 307) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n16, n13n17]) (by decide)) (runD V_n13r0.down c_n13w40.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 311) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n18, n13n19]) (by decide)) (ext_peel (p := 313) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n20, n13n21]) (by decide))) (ext_split (runD V_n13r0.down c_n13w45.down (by decide) (by decide)) (ext_peel (p := 317) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n22, n13n23]) (by decide))))) (ext_split (ext_split (runD V_n13r0.down c_n13w48.down (by decide) (by decide)) (ext_split (ext_peel (p := 331) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n24, n13n25]) (by decide)) (runD V_n13r0.down c_n13w51.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 337) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n26, n13n27]) (by decide)) (runD V_n13r0.down c_n13w54.down (by decide) (by decide))) (ext_split (ext_peel (p := 347) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n28, n13n29]) (by decide)) (ext_peel (p := 349) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n30, n13n31]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n13r0.down c_n13w59.down (by decide) (by decide)) (ext_split (ext_peel (p := 353) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n32, n13n33]) (by decide)) (runD V_n13r0.down c_n13w62.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 359) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n34, n13n35]) (by decide)) (runD V_n13r0.down c_n13w65.down (by decide) (by decide))) (ext_split (ext_peel (p := 367) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n36, n13n37]) (by decide)) (runD V_n13r0.down c_n13w68.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 373) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n38, n13n39]) (by decide)) (ext_split (runD V_n13r0.down c_n13w71.down (by decide) (by decide)) (ext_peel (p := 379) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n40, n13n41]) (by decide)))) (ext_split (ext_split (runD V_n13r0.down c_n13w74.down (by decide) (by decide)) (ext_peel (p := 383) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n42, n13n43]) (by decide))) (ext_split (runD V_n13r0.down c_n13w77.down (by decide) (by decide)) (ext_peel (p := 389) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n44, n13n45]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n13r0.down c_n13w80.down (by decide) (by decide)) (ext_split (ext_peel (p := 397) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n46, n13n47]) (by decide)) (runD V_n13r0.down c_n13w83.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 401) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n48, n13n49]) (by decide)) (runD V_n13r0.down c_n13w86.down (by decide) (by decide))) (ext_split (ext_peel (p := 409) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n50, n13n51]) (by decide)) (runD V_n13r0.down c_n13w89.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 419) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n52, n13n53]) (by decide)) (ext_split (ext_peel (p := 421) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n54, n13n55]) (by decide)) (runD V_n13r0.down c_n13w94.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 431) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n56, n13n57]) (by decide)) (ext_peel (p := 433) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n58, n13n59]) (by decide))) (ext_split (runD V_n13r0.down c_n13w99.down (by decide) (by decide)) (ext_peel (p := 439) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n60, n13n61]) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n13r0.down c_n13w102.down (by decide) (by decide)) (ext_split (ext_peel (p := 443) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n62, n13n63]) (by decide)) (runD V_n13r0.down c_n13w105.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 449) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n64, n13n65]) (by decide)) (runD V_n13r0.down c_n13w108.down (by decide) (by decide))) (ext_split (ext_peel (p := 457) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n66, n13n67]) (by decide)) (runD V_n13r0.down c_n13w111.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 461) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n68, n13n69]) (by decide)) (ext_split (ext_peel (p := 463) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n70, n13n71]) (by decide)) (runD V_n13r0.down c_n13w116.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 467) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n72, n13n73]) (by decide)) (runD V_n13r0.down c_n13w119.down (by decide) (by decide))) (ext_split (ext_peel (p := 479) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n74, n13n75]) (by decide)) (runD V_n13r0.down c_n13w122.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 487) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n76, n13n77]) (by decide)) (ext_split (runD V_n13r0.down c_n13w125.down (by decide) (by decide)) (ext_peel (p := 491) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n78, n13n79]) (by decide)))) (ext_split (ext_split (runD V_n13r0.down c_n13w128.down (by decide) (by decide)) (ext_peel (p := 499) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n80, n13n81]) (by decide))) (ext_split (runD V_n13r0.down c_n13w131.down (by decide) (by decide)) (ext_peel (p := 503) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n82, n13n83]) (by decide))))) (ext_split (ext_split (runD V_n13r0.down c_n13w134.down (by decide) (by decide)) (ext_split (ext_peel (p := 509) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n84, n13n85]) (by decide)) (runD V_n13r0.down c_n13w137.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 521) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n86, n13n87]) (by decide)) (ext_peel (p := 523) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n88, n13n89]) (by decide))) (ext_split (runD V_n13r0.down c_n13w142.down (by decide) (by decide)) (ext_peel (p := 541) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n90, n13n91]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n13r0.down c_n13w145.down (by decide) (by decide)) (ext_split (ext_peel (p := 547) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n92, n13n93]) (by decide)) (runD V_n13r0.down c_n13w148.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 557) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n94, n13n95]) (by decide)) (runD V_n13r0.down c_n13w151.down (by decide) (by decide))) (ext_split (ext_peel (p := 563) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n96, n13n97]) (by decide)) (runD V_n13r0.down c_n13w154.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 569) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n98, n13n99]) (by decide)) (ext_split (ext_peel (p := 571) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n100, n13n101]) (by decide)) (runD V_n13r0.down c_n13w159.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 577) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n102, n13n103]) (by decide)) (runD V_n13r0.down c_n13w162.down (by decide) (by decide))) (ext_split (runD V_n13r0.down c_n13w163.down (by decide) (by decide)) (runD V_n13r0.down c_n13w164.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n13r0.down c_n13w165.down (by decide) (by decide)) (ext_split (runD V_n13r0.down c_n13w166.down (by decide) (by decide)) (runD V_n13r0.down c_n13w167.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n13r0.down c_n13w168.down (by decide) (by decide)) (runD V_n13r0.down c_n13w169.down (by decide) (by decide))) (ext_split (runD V_n13r0.down c_n13w170.down (by decide) (by decide)) (runD V_n13r0.down c_n13w171.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n13r0.down c_n13w172.down (by decide) (by decide)) (ext_split (runD V_n13r0.down c_n13w173.down (by decide) (by decide)) (runD V_n13r0.down c_n13w174.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n13r0.down c_n13w175.down (by decide) (by decide)) (runD V_n13r0.down c_n13w176.down (by decide) (by decide))) (ext_split (runD V_n13r0.down c_n13w177.down (by decide) (by decide)) (runD V_n13r0.down c_n13w178.down (by decide) (by decide)))))))))

private def F_n13r105 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 4)]
private def I_n13r105 : List (ℕ × ℕ) := [(0, 1), (3, 320826292866), (320826292868, 320826292869), (323387089515, 323387089516), (323387089518, 644213382381), (644213382383, 644213382384)]
private def V_n13r105 : PLift (RootOK F_n13r105 I_n13r105 = true) := ⟨by decide +kernel⟩
private def c_n13w179 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 181 283 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w180 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 283 293 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w181 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 293 307 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w182 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 307 311 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w183 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 311 313 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w184 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 313 317 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w185 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 317 331 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w186 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 331 337 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w187 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 337 347 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w188 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 347 349 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w189 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 349 353 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w190 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 353 359 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w191 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 359 367 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w192 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 367 373 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w193 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 373 379 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w194 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 379 383 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w195 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 383 389 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w196 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 389 397 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w197 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 397 401 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w198 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 401 409 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w199 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 409 419 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w200 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 419 421 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w201 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 421 431 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w202 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 431 433 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w203 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 433 439 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w204 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 439 443 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w205 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 443 449 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w206 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 449 457 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w207 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 457 461 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w208 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 461 463 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w209 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 463 467 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w210 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 467 479 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w211 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 479 487 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w212 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 487 491 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w213 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 491 499 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w214 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 499 503 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w215 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 503 509 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w216 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 509 521 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w217 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 521 523 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w218 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 523 541 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w219 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 541 547 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w220 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 547 557 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w221 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 557 563 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w222 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 563 569 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w223 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 569 577 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w224 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 577 593 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w225 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 593 601 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w226 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 601 613 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w227 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 613 619 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w228 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 619 643 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w229 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 643 659 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w230 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 659 691 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w231 : PLift ((go 3 F_n13r105 (pp F_n13r105) (ps F_n13r105) 691 0 I_n13r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n105 : Ext F_n13r105 181 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n13r105.down c_n13w179.down (by decide) (by decide)) (ext_split (runD V_n13r105.down c_n13w180.down (by decide) (by decide)) (runD V_n13r105.down c_n13w181.down (by decide) (by decide)))) (ext_split (runD V_n13r105.down c_n13w182.down (by decide) (by decide)) (ext_split (runD V_n13r105.down c_n13w183.down (by decide) (by decide)) (runD V_n13r105.down c_n13w184.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n13r105.down c_n13w185.down (by decide) (by decide)) (ext_split (runD V_n13r105.down c_n13w186.down (by decide) (by decide)) (runD V_n13r105.down c_n13w187.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n13r105.down c_n13w188.down (by decide) (by decide)) (runD V_n13r105.down c_n13w189.down (by decide) (by decide))) (ext_split (runD V_n13r105.down c_n13w190.down (by decide) (by decide)) (runD V_n13r105.down c_n13w191.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n13r105.down c_n13w192.down (by decide) (by decide)) (ext_split (runD V_n13r105.down c_n13w193.down (by decide) (by decide)) (runD V_n13r105.down c_n13w194.down (by decide) (by decide)))) (ext_split (runD V_n13r105.down c_n13w195.down (by decide) (by decide)) (ext_split (runD V_n13r105.down c_n13w196.down (by decide) (by decide)) (runD V_n13r105.down c_n13w197.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n13r105.down c_n13w198.down (by decide) (by decide)) (ext_split (runD V_n13r105.down c_n13w199.down (by decide) (by decide)) (runD V_n13r105.down c_n13w200.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n13r105.down c_n13w201.down (by decide) (by decide)) (runD V_n13r105.down c_n13w202.down (by decide) (by decide))) (ext_split (runD V_n13r105.down c_n13w203.down (by decide) (by decide)) (runD V_n13r105.down c_n13w204.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n13r105.down c_n13w205.down (by decide) (by decide)) (ext_split (runD V_n13r105.down c_n13w206.down (by decide) (by decide)) (runD V_n13r105.down c_n13w207.down (by decide) (by decide)))) (ext_split (runD V_n13r105.down c_n13w208.down (by decide) (by decide)) (ext_split (runD V_n13r105.down c_n13w209.down (by decide) (by decide)) (runD V_n13r105.down c_n13w210.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n13r105.down c_n13w211.down (by decide) (by decide)) (ext_split (runD V_n13r105.down c_n13w212.down (by decide) (by decide)) (runD V_n13r105.down c_n13w213.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n13r105.down c_n13w214.down (by decide) (by decide)) (runD V_n13r105.down c_n13w215.down (by decide) (by decide))) (ext_split (runD V_n13r105.down c_n13w216.down (by decide) (by decide)) (runD V_n13r105.down c_n13w217.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n13r105.down c_n13w218.down (by decide) (by decide)) (ext_split (runD V_n13r105.down c_n13w219.down (by decide) (by decide)) (runD V_n13r105.down c_n13w220.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n13r105.down c_n13w221.down (by decide) (by decide)) (runD V_n13r105.down c_n13w222.down (by decide) (by decide))) (ext_split (runD V_n13r105.down c_n13w223.down (by decide) (by decide)) (runD V_n13r105.down c_n13w224.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n13r105.down c_n13w225.down (by decide) (by decide)) (ext_split (runD V_n13r105.down c_n13w226.down (by decide) (by decide)) (runD V_n13r105.down c_n13w227.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n13r105.down c_n13w228.down (by decide) (by decide)) (runD V_n13r105.down c_n13w229.down (by decide) (by decide))) (ext_split (runD V_n13r105.down c_n13w230.down (by decide) (by decide)) (runD V_n13r105.down c_n13w231.down (by decide) (by decide))))))))

private def F_n13r106 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (179, 5)]
private def I_n13r106 : List (ℕ × ℕ) := [(0, 1), (3, 57427906424172), (57427906424174, 57427906424175), (57886289023185, 57886289023186), (57886289023188, 115314195447357), (115314195447359, 115314195447360)]
private def V_n13r106 : PLift (RootOK F_n13r106 I_n13r106 = true) := ⟨by decide +kernel⟩
private def c_n13w232 : PLift ((go 3 F_n13r106 (pp F_n13r106) (ps F_n13r106) 181 0 I_n13r106 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n106 : Ext F_n13r106 181 0 3 :=
  (runD V_n13r106.down c_n13w232.down (by decide) (by decide))

private def F_n13r107 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2)]
private def I_n13r107 : List (ℕ × ℕ) := [(0, 1), (3, 18098034), (18098036, 18098037), (18295515, 18295516), (18295518, 36393549), (36393551, 36393552)]
private def V_n13r107 : PLift (RootOK F_n13r107 I_n13r107 = true) := ⟨by decide +kernel⟩
private def c_n13w233 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 243 251 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r108 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (251, 1)]
private def I_n13r108 : List (ℕ × ℕ) := [(0, 1), (3, 4579000836), (4579000838, 4579000839), (4592174265, 4592174266), (4592174268, 9171175101), (9171175103, 9171175104)]
private def V_n13r108 : PLift (RootOK F_n13r108 I_n13r108 = true) := ⟨by decide +kernel⟩
private def c_n13w234 : PLift ((go 2 F_n13r108 (pp F_n13r108) (ps F_n13r108) 253 0 I_n13r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n107 : Ext F_n13r108 253 0 2 :=
  (runD V_n13r108.down c_n13w234.down (by decide) (by decide))

private def F_n13r109 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (251, 2)]
private def I_n13r109 : List (ℕ × ℕ) := [(0, 1), (3, 1149365604138), (1149365604140, 1149365604141), (1152635740515, 1152635740516), (1152635740518, 2302001344653), (2302001344655, 2302001344656)]
private def V_n13r109 : PLift (RootOK F_n13r109 I_n13r109 = true) := ⟨by decide +kernel⟩
private def c_n13w235 : PLift ((go 2 F_n13r109 (pp F_n13r109) (ps F_n13r109) 253 0 I_n13r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n108 : Ext F_n13r109 253 0 2 :=
  (runD V_n13r109.down c_n13w235.down (by decide) (by decide))

private def F_n13r110 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (251, 3)]
private def I_n13r110 : List (ℕ × ℕ) := [(0, 1), (3, 288490803032940), (288490803032942, 288490803032943), (289311570869265, 289311570869266), (289311570869268, 577802373902205), (577802373902207, 577802373902208)]
private def V_n13r110 : PLift (RootOK F_n13r110 I_n13r110 = true) := ⟨by decide +kernel⟩
private def c_n13w236 : PLift ((go 2 F_n13r110 (pp F_n13r110) (ps F_n13r110) 253 0 I_n13r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n109 : Ext F_n13r110 253 0 2 :=
  (runD V_n13r110.down c_n13w236.down (by decide) (by decide))

private def c_n13w237 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 253 257 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r111 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (257, 1)]
private def I_n13r111 : List (ℕ × ℕ) := [(0, 1), (3, 4687589058), (4687589060, 4687589061), (4701947355, 4701947356), (4701947358, 9389536413), (9389536415, 9389536416)]
private def V_n13r111 : PLift (RootOK F_n13r111 I_n13r111 = true) := ⟨by decide +kernel⟩
private def c_n13w238 : PLift ((go 2 F_n13r111 (pp F_n13r111) (ps F_n13r111) 259 0 I_n13r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n110 : Ext F_n13r111 259 0 2 :=
  (runD V_n13r111.down c_n13w238.down (by decide) (by decide))

private def F_n13r112 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (257, 2)]
private def I_n13r112 : List (ℕ × ℕ) := [(0, 1), (3, 1204746782226), (1204746782228, 1204746782229), (1208400470235, 1208400470236), (1208400470238, 2413147252461), (2413147252463, 2413147252464)]
private def V_n13r112 : PLift (RootOK F_n13r112 I_n13r112 = true) := ⟨by decide +kernel⟩
private def c_n13w239 : PLift ((go 2 F_n13r112 (pp F_n13r112) (ps F_n13r112) 259 0 I_n13r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n111 : Ext F_n13r112 259 0 2 :=
  (runD V_n13r112.down c_n13w239.down (by decide) (by decide))

private def F_n13r113 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (257, 3)]
private def I_n13r113 : List (ℕ × ℕ) := [(0, 1), (3, 309619959426402), (309619959426404, 309619959426405), (310558920850395, 310558920850396), (310558920850398, 620178880276797), (620178880276799, 620178880276800)]
private def V_n13r113 : PLift (RootOK F_n13r113 I_n13r113 = true) := ⟨by decide +kernel⟩
private def c_n13w240 : PLift ((go 2 F_n13r113 (pp F_n13r113) (ps F_n13r113) 259 0 I_n13r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n112 : Ext F_n13r113 259 0 2 :=
  (runD V_n13r113.down c_n13w240.down (by decide) (by decide))

private def c_n13w241 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 259 263 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r114 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (263, 1)]
private def I_n13r114 : List (ℕ × ℕ) := [(0, 1), (3, 4796177280), (4796177282, 4796177283), (4811720445, 4811720446), (4811720448, 9607897725), (9607897727, 9607897728)]
private def V_n13r114 : PLift (RootOK F_n13r114 I_n13r114 = true) := ⟨by decide +kernel⟩
private def c_n13w242 : PLift ((go 2 F_n13r114 (pp F_n13r114) (ps F_n13r114) 265 0 I_n13r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n113 : Ext F_n13r114 265 0 2 :=
  (runD V_n13r114.down c_n13w242.down (by decide) (by decide))

private def F_n13r115 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (263, 2)]
private def I_n13r115 : List (ℕ × ℕ) := [(0, 1), (3, 1261431018978), (1261431018980, 1261431018981), (1265482477035, 1265482477036), (1265482477038, 2526913496013), (2526913496015, 2526913496016)]
private def V_n13r115 : PLift (RootOK F_n13r115 I_n13r115 = true) := ⟨by decide +kernel⟩
private def c_n13w243 : PLift ((go 2 F_n13r115 (pp F_n13r115) (ps F_n13r115) 265 0 I_n13r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n114 : Ext F_n13r115 265 0 2 :=
  (runD V_n13r115.down c_n13w243.down (by decide) (by decide))

private def F_n13r116 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (263, 3)]
private def I_n13r116 : List (ℕ × ℕ) := [(0, 1), (3, 331756394385552), (331756394385554, 331756394385555), (332821891460205, 332821891460206), (332821891460208, 664578285845757), (664578285845759, 664578285845760)]
private def V_n13r116 : PLift (RootOK F_n13r116 I_n13r116 = true) := ⟨by decide +kernel⟩
private def c_n13w244 : PLift ((go 2 F_n13r116 (pp F_n13r116) (ps F_n13r116) 265 0 I_n13r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n115 : Ext F_n13r116 265 0 2 :=
  (runD V_n13r116.down c_n13w244.down (by decide) (by decide))

private def c_n13w245 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 265 269 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r117 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (269, 1)]
private def I_n13r117 : List (ℕ × ℕ) := [(0, 1), (3, 4904765502), (4904765504, 4904765505), (4921493535, 4921493536), (4921493538, 9826259037), (9826259039, 9826259040)]
private def V_n13r117 : PLift (RootOK F_n13r117 I_n13r117 = true) := ⟨by decide +kernel⟩
private def c_n13w246 : PLift ((go 2 F_n13r117 (pp F_n13r117) (ps F_n13r117) 271 0 I_n13r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n116 : Ext F_n13r117 271 0 2 :=
  (runD V_n13r117.down c_n13w246.down (by decide) (by decide))

private def F_n13r118 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (269, 2)]
private def I_n13r118 : List (ℕ × ℕ) := [(0, 1), (3, 1319418314394), (1319418314396, 1319418314397), (1323881760915, 1323881760916), (1323881760918, 2643300075309), (2643300075311, 2643300075312)]
private def V_n13r118 : PLift (RootOK F_n13r118 I_n13r118 = true) := ⟨by decide +kernel⟩
private def c_n13w247 : PLift ((go 2 F_n13r118 (pp F_n13r118) (ps F_n13r118) 271 0 I_n13r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n117 : Ext F_n13r118 271 0 2 :=
  (runD V_n13r118.down c_n13w247.down (by decide) (by decide))

private def F_n13r119 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (269, 3)]
private def I_n13r119 : List (ℕ × ℕ) := [(0, 1), (3, 354923562966342), (354923562966344, 354923562966345), (356124193686135, 356124193686136), (356124193686138, 711047756652477), (711047756652479, 711047756652480)]
private def V_n13r119 : PLift (RootOK F_n13r119 I_n13r119 = true) := ⟨by decide +kernel⟩
private def c_n13w248 : PLift ((go 2 F_n13r119 (pp F_n13r119) (ps F_n13r119) 271 0 I_n13r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n118 : Ext F_n13r119 271 0 2 :=
  (runD V_n13r119.down c_n13w248.down (by decide) (by decide))

private def F_n13r120 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (271, 1)]
private def I_n13r120 : List (ℕ × ℕ) := [(0, 1), (3, 4940961576), (4940961578, 4940961579), (4958084565, 4958084566), (4958084568, 9899046141), (9899046143, 9899046144)]
private def V_n13r120 : PLift (RootOK F_n13r120 I_n13r120 = true) := ⟨by decide +kernel⟩
private def c_n13w249 : PLift ((go 2 F_n13r120 (pp F_n13r120) (ps F_n13r120) 273 0 I_n13r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n119 : Ext F_n13r120 273 0 2 :=
  (runD V_n13r120.down c_n13w249.down (by decide) (by decide))

private def F_n13r121 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (271, 2)]
private def I_n13r121 : List (ℕ × ℕ) := [(0, 1), (3, 1339036981458), (1339036981460, 1339036981461), (1343640917115, 1343640917116), (1343640917118, 2682677898573), (2682677898575, 2682677898576)]
private def V_n13r121 : PLift (RootOK F_n13r121 I_n13r121 = true) := ⟨by decide +kernel⟩
private def c_n13w250 : PLift ((go 2 F_n13r121 (pp F_n13r121) (ps F_n13r121) 273 0 I_n13r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n120 : Ext F_n13r121 273 0 2 :=
  (runD V_n13r121.down c_n13w250.down (by decide) (by decide))

private def F_n13r122 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (271, 3)]
private def I_n13r122 : List (ℕ × ℕ) := [(0, 1), (3, 362879058369480), (362879058369482, 362879058369483), (364126688538165, 364126688538166), (364126688538168, 727005746907645), (727005746907647, 727005746907648)]
private def V_n13r122 : PLift (RootOK F_n13r122 I_n13r122 = true) := ⟨by decide +kernel⟩
private def c_n13w251 : PLift ((go 2 F_n13r122 (pp F_n13r122) (ps F_n13r122) 273 0 I_n13r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n121 : Ext F_n13r122 273 0 2 :=
  (runD V_n13r122.down c_n13w251.down (by decide) (by decide))

private def c_n13w252 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 273 277 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r123 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (277, 1)]
private def I_n13r123 : List (ℕ × ℕ) := [(0, 1), (3, 5049549798), (5049549800, 5049549801), (5067857655, 5067857656), (5067857658, 10117407453), (10117407455, 10117407456)]
private def V_n13r123 : PLift (RootOK F_n13r123 I_n13r123 = true) := ⟨by decide +kernel⟩
private def c_n13w253 : PLift ((go 2 F_n13r123 (pp F_n13r123) (ps F_n13r123) 279 0 I_n13r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n122 : Ext F_n13r123 279 0 2 :=
  (runD V_n13r123.down c_n13w253.down (by decide) (by decide))

private def F_n13r124 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (277, 2)]
private def I_n13r124 : List (ℕ × ℕ) := [(0, 1), (3, 1398761688426), (1398761688428, 1398761688429), (1403796570435, 1403796570436), (1403796570438, 2802558258861), (2802558258863, 2802558258864)]
private def V_n13r124 : PLift (RootOK F_n13r124 I_n13r124 = true) := ⟨by decide +kernel⟩
private def c_n13w254 : PLift ((go 2 F_n13r124 (pp F_n13r124) (ps F_n13r124) 279 0 I_n13r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n123 : Ext F_n13r124 279 0 2 :=
  (runD V_n13r124.down c_n13w254.down (by decide) (by decide))

private def F_n13r125 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (277, 3)]
private def I_n13r125 : List (ℕ × ℕ) := [(0, 1), (3, 387457024088382), (387457024088384, 387457024088385), (388851650010495, 388851650010496), (388851650010498, 776308674098877), (776308674098879, 776308674098880)]
private def V_n13r125 : PLift (RootOK F_n13r125 I_n13r125 = true) := ⟨by decide +kernel⟩
private def c_n13w255 : PLift ((go 2 F_n13r125 (pp F_n13r125) (ps F_n13r125) 279 0 I_n13r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n124 : Ext F_n13r125 279 0 2 :=
  (runD V_n13r125.down c_n13w255.down (by decide) (by decide))

private def c_n13w256 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 279 281 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r126 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (281, 1)]
private def I_n13r126 : List (ℕ × ℕ) := [(0, 1), (3, 5121941946), (5121941948, 5121941949), (5141039715, 5141039716), (5141039718, 10262981661), (10262981663, 10262981664)]
private def V_n13r126 : PLift (RootOK F_n13r126 I_n13r126 = true) := ⟨by decide +kernel⟩
private def c_n13w257 : PLift ((go 2 F_n13r126 (pp F_n13r126) (ps F_n13r126) 283 0 I_n13r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n125 : Ext F_n13r126 283 0 2 :=
  (runD V_n13r126.down c_n13w257.down (by decide) (by decide))

private def F_n13r127 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (281, 2)]
private def I_n13r127 : List (ℕ × ℕ) := [(0, 1), (3, 1439302081218), (1439302081220, 1439302081221), (1444632159915, 1444632159916), (1444632159918, 2883934241133), (2883934241135, 2883934241136)]
private def V_n13r127 : PLift (RootOK F_n13r127 I_n13r127 = true) := ⟨by decide +kernel⟩
private def c_n13w258 : PLift ((go 2 F_n13r127 (pp F_n13r127) (ps F_n13r127) 283 0 I_n13r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n126 : Ext F_n13r127 283 0 2 :=
  (runD V_n13r127.down c_n13w258.down (by decide) (by decide))

private def F_n13r128 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (281, 3)]
private def I_n13r128 : List (ℕ × ℕ) := [(0, 1), (3, 404443921216650), (404443921216652, 404443921216653), (405941636936115, 405941636936116), (405941636936118, 810385558152765), (810385558152767, 810385558152768)]
private def V_n13r128 : PLift (RootOK F_n13r128 I_n13r128 = true) := ⟨by decide +kernel⟩
private def c_n13w259 : PLift ((go 2 F_n13r128 (pp F_n13r128) (ps F_n13r128) 283 0 I_n13r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n127 : Ext F_n13r128 283 0 2 :=
  (runD V_n13r128.down c_n13w259.down (by decide) (by decide))

private def F_n13r129 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (283, 1)]
private def I_n13r129 : List (ℕ × ℕ) := [(0, 1), (3, 5158138020), (5158138022, 5158138023), (5177630745, 5177630746), (5177630748, 10335768765), (10335768767, 10335768768)]
private def V_n13r129 : PLift (RootOK F_n13r129 I_n13r129 = true) := ⟨by decide +kernel⟩
private def c_n13w260 : PLift ((go 2 F_n13r129 (pp F_n13r129) (ps F_n13r129) 285 0 I_n13r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n128 : Ext F_n13r129 285 0 2 :=
  (runD V_n13r129.down c_n13w260.down (by decide) (by decide))

private def F_n13r130 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (283, 2)]
private def I_n13r130 : List (ℕ × ℕ) := [(0, 1), (3, 1459789454058), (1459789454060, 1459789454061), (1465269500835, 1465269500836), (1465269500838, 2925058954893), (2925058954895, 2925058954896)]
private def V_n13r130 : PLift (RootOK F_n13r130 I_n13r130 = true) := ⟨by decide +kernel⟩
private def c_n13w261 : PLift ((go 2 F_n13r130 (pp F_n13r130) (ps F_n13r130) 285 0 I_n13r130 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n129 : Ext F_n13r130 285 0 2 :=
  (runD V_n13r130.down c_n13w261.down (by decide) (by decide))

private def F_n13r131 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (283, 3)]
private def I_n13r131 : List (ℕ × ℕ) := [(0, 1), (3, 413120451892812), (413120451892814, 413120451892815), (414671268736305, 414671268736306), (414671268736308, 827791720629117), (827791720629119, 827791720629120)]
private def V_n13r131 : PLift (RootOK F_n13r131 I_n13r131 = true) := ⟨by decide +kernel⟩
private def c_n13w262 : PLift ((go 2 F_n13r131 (pp F_n13r131) (ps F_n13r131) 285 0 I_n13r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n130 : Ext F_n13r131 285 0 2 :=
  (runD V_n13r131.down c_n13w262.down (by decide) (by decide))

private def c_n13w263 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 285 293 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r132 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (293, 1)]
private def I_n13r132 : List (ℕ × ℕ) := [(0, 1), (3, 5339118390), (5339118392, 5339118393), (5360585895, 5360585896), (5360585898, 10699704285), (10699704287, 10699704288)]
private def V_n13r132 : PLift (RootOK F_n13r132 I_n13r132 = true) := ⟨by decide +kernel⟩
private def c_n13w264 : PLift ((go 2 F_n13r132 (pp F_n13r132) (ps F_n13r132) 295 0 I_n13r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n131 : Ext F_n13r132 295 0 2 :=
  (runD V_n13r132.down c_n13w264.down (by decide) (by decide))

private def F_n13r133 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (293, 2)]
private def I_n13r133 : List (ℕ × ℕ) := [(0, 1), (3, 1564398082698), (1564398082700, 1564398082701), (1570651667235, 1570651667236), (1570651667238, 3135049749933), (3135049749935, 3135049749936)]
private def V_n13r133 : PLift (RootOK F_n13r133 I_n13r133 = true) := ⟨by decide +kernel⟩
private def c_n13w265 : PLift ((go 2 F_n13r133 (pp F_n13r133) (ps F_n13r133) 295 0 I_n13r133 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n132 : Ext F_n13r133 295 0 2 :=
  (runD V_n13r133.down c_n13w265.down (by decide) (by decide))

private def F_n13r134 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (293, 3)]
private def I_n13r134 : List (ℕ × ℕ) := [(0, 1), (3, 458368674624942), (458368674624944, 458368674624945), (460200938499855, 460200938499856), (460200938499858, 918569613124797), (918569613124799, 918569613124800)]
private def V_n13r134 : PLift (RootOK F_n13r134 I_n13r134 = true) := ⟨by decide +kernel⟩
private def c_n13w266 : PLift ((go 2 F_n13r134 (pp F_n13r134) (ps F_n13r134) 295 0 I_n13r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n133 : Ext F_n13r134 295 0 2 :=
  (runD V_n13r134.down c_n13w266.down (by decide) (by decide))

private def c_n13w267 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 295 307 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r135 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (307, 1)]
private def I_n13r135 : List (ℕ × ℕ) := [(0, 1), (3, 5592490908), (5592490910, 5592490911), (5616723105, 5616723106), (5616723108, 11209214013), (11209214015, 11209214016)]
private def V_n13r135 : PLift (RootOK F_n13r135 I_n13r135 = true) := ⟨by decide +kernel⟩
private def c_n13w268 : PLift ((go 2 F_n13r135 (pp F_n13r135) (ps F_n13r135) 309 0 I_n13r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n134 : Ext F_n13r135 309 0 2 :=
  (runD V_n13r135.down c_n13w268.down (by decide) (by decide))

private def F_n13r136 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (307, 2)]
private def I_n13r136 : List (ℕ × ℕ) := [(0, 1), (3, 1716931103226), (1716931103228, 1716931103229), (1724333993235, 1724333993236), (1724333993238, 3441265096461), (3441265096463, 3441265096464)]
private def V_n13r136 : PLift (RootOK F_n13r136 I_n13r136 = true) := ⟨by decide +kernel⟩
private def c_n13w269 : PLift ((go 2 F_n13r136 (pp F_n13r136) (ps F_n13r136) 309 0 I_n13r136 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n135 : Ext F_n13r136 309 0 2 :=
  (runD V_n13r136.down c_n13w269.down (by decide) (by decide))

private def F_n13r137 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (307, 3)]
private def I_n13r137 : List (ℕ × ℕ) := [(0, 1), (3, 527097885084852), (527097885084854, 527097885084855), (529370535923145, 529370535923146), (529370535923148, 1056468421007997), (1056468421007999, 1056468421008000)]
private def V_n13r137 : PLift (RootOK F_n13r137 I_n13r137 = true) := ⟨by decide +kernel⟩
private def c_n13w270 : PLift ((go 2 F_n13r137 (pp F_n13r137) (ps F_n13r137) 309 0 I_n13r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n136 : Ext F_n13r137 309 0 2 :=
  (runD V_n13r137.down c_n13w270.down (by decide) (by decide))

private def c_n13w271 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 309 311 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r138 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (311, 1)]
private def I_n13r138 : List (ℕ × ℕ) := [(0, 1), (3, 5664883056), (5664883058, 5664883059), (5689905165, 5689905166), (5689905168, 11354788221), (11354788223, 11354788224)]
private def V_n13r138 : PLift (RootOK F_n13r138 I_n13r138 = true) := ⟨by decide +kernel⟩
private def c_n13w272 : PLift ((go 2 F_n13r138 (pp F_n13r138) (ps F_n13r138) 313 0 I_n13r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n137 : Ext F_n13r138 313 0 2 :=
  (runD V_n13r138.down c_n13w272.down (by decide) (by decide))

private def F_n13r139 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (311, 2)]
private def I_n13r139 : List (ℕ × ℕ) := [(0, 1), (3, 1761815024898), (1761815024900, 1761815024901), (1769560506315, 1769560506316), (1769560506318, 3531375531213), (3531375531215, 3531375531216)]
private def V_n13r139 : PLift (RootOK F_n13r139 I_n13r139 = true) := ⟨by decide +kernel⟩
private def c_n13w273 : PLift ((go 2 F_n13r139 (pp F_n13r139) (ps F_n13r139) 313 0 I_n13r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n138 : Ext F_n13r139 313 0 2 :=
  (runD V_n13r139.down c_n13w273.down (by decide) (by decide))

private def F_n13r140 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (311, 3)]
private def I_n13r140 : List (ℕ × ℕ) := [(0, 1), (3, 547924509137760), (547924509137762, 547924509137763), (550333317463965, 550333317463966), (550333317463968, 1098257826601725), (1098257826601727, 1098257826601728)]
private def V_n13r140 : PLift (RootOK F_n13r140 I_n13r140 = true) := ⟨by decide +kernel⟩
private def c_n13w274 : PLift ((go 2 F_n13r140 (pp F_n13r140) (ps F_n13r140) 313 0 I_n13r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n139 : Ext F_n13r140 313 0 2 :=
  (runD V_n13r140.down c_n13w274.down (by decide) (by decide))

private def F_n13r141 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (313, 1)]
private def I_n13r141 : List (ℕ × ℕ) := [(0, 1), (3, 5701079130), (5701079132, 5701079133), (5726496195, 5726496196), (5726496198, 11427575325), (11427575327, 11427575328)]
private def V_n13r141 : PLift (RootOK F_n13r141 I_n13r141 = true) := ⟨by decide +kernel⟩
private def c_n13w275 : PLift ((go 2 F_n13r141 (pp F_n13r141) (ps F_n13r141) 315 0 I_n13r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n140 : Ext F_n13r141 315 0 2 :=
  (runD V_n13r141.down c_n13w275.down (by decide) (by decide))

private def F_n13r142 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (313, 2)]
private def I_n13r142 : List (ℕ × ℕ) := [(0, 1), (3, 1784474162178), (1784474162180, 1784474162181), (1792393309035, 1792393309036), (1792393309038, 3576867471213), (3576867471215, 3576867471216)]
private def V_n13r142 : PLift (RootOK F_n13r142 I_n13r142 = true) := ⟨by decide +kernel⟩
private def c_n13w276 : PLift ((go 2 F_n13r142 (pp F_n13r142) (ps F_n13r142) 315 0 I_n13r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n141 : Ext F_n13r142 315 0 2 :=
  (runD V_n13r142.down c_n13w276.down (by decide) (by decide))

private def F_n13r143 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (313, 3)]
private def I_n13r143 : List (ℕ × ℕ) := [(0, 1), (3, 558540449156202), (558540449156204, 558540449156205), (561019105727955, 561019105727956), (561019105727958, 1119559554884157), (1119559554884159, 1119559554884160)]
private def V_n13r143 : PLift (RootOK F_n13r143 I_n13r143 = true) := ⟨by decide +kernel⟩
private def c_n13w277 : PLift ((go 2 F_n13r143 (pp F_n13r143) (ps F_n13r143) 315 0 I_n13r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n142 : Ext F_n13r143 315 0 2 :=
  (runD V_n13r143.down c_n13w277.down (by decide) (by decide))

private def c_n13w278 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 315 317 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r144 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (317, 1)]
private def I_n13r144 : List (ℕ × ℕ) := [(0, 1), (3, 5773471278), (5773471280, 5773471281), (5799678255, 5799678256), (5799678258, 11573149533), (11573149535, 11573149536)]
private def V_n13r144 : PLift (RootOK F_n13r144 I_n13r144 = true) := ⟨by decide +kernel⟩
private def c_n13w279 : PLift ((go 2 F_n13r144 (pp F_n13r144) (ps F_n13r144) 319 0 I_n13r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n143 : Ext F_n13r144 319 0 2 :=
  (runD V_n13r144.down c_n13w279.down (by decide) (by decide))

private def F_n13r145 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (317, 2)]
private def I_n13r145 : List (ℕ × ℕ) := [(0, 1), (3, 1830226789626), (1830226789628, 1830226789629), (1838498006835, 1838498006836), (1838498006838, 3668724796461), (3668724796463, 3668724796464)]
private def V_n13r145 : PLift (RootOK F_n13r145 I_n13r145 = true) := ⟨by decide +kernel⟩
private def c_n13w280 : PLift ((go 2 F_n13r145 (pp F_n13r145) (ps F_n13r145) 319 0 I_n13r145 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n144 : Ext F_n13r145 319 0 2 :=
  (runD V_n13r145.down c_n13w280.down (by decide) (by decide))

private def F_n13r146 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (317, 3)]
private def I_n13r146 : List (ℕ × ℕ) := [(0, 1), (3, 580181928705942), (580181928705944, 580181928705945), (582803868166695, 582803868166696), (582803868166698, 1162985796872637), (1162985796872639, 1162985796872640)]
private def V_n13r146 : PLift (RootOK F_n13r146 I_n13r146 = true) := ⟨by decide +kernel⟩
private def c_n13w281 : PLift ((go 2 F_n13r146 (pp F_n13r146) (ps F_n13r146) 319 0 I_n13r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n145 : Ext F_n13r146 319 0 2 :=
  (runD V_n13r146.down c_n13w281.down (by decide) (by decide))

private def c_n13w282 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 319 331 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r147 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (331, 1)]
private def I_n13r147 : List (ℕ × ℕ) := [(0, 1), (3, 6026843796), (6026843798, 6026843799), (6055815465, 6055815466), (6055815468, 12082659261), (12082659263, 12082659264)]
private def V_n13r147 : PLift (RootOK F_n13r147 I_n13r147 = true) := ⟨by decide +kernel⟩
private def c_n13w283 : PLift ((go 2 F_n13r147 (pp F_n13r147) (ps F_n13r147) 333 0 I_n13r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n146 : Ext F_n13r147 333 0 2 :=
  (runD V_n13r147.down c_n13w283.down (by decide) (by decide))

private def F_n13r148 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (331, 2)]
private def I_n13r148 : List (ℕ × ℕ) := [(0, 1), (3, 1994921691018), (1994921691020, 1994921691021), (2004474918915, 2004474918916), (2004474918918, 3999396609933), (3999396609935, 3999396609936)]
private def V_n13r148 : PLift (RootOK F_n13r148 I_n13r148 = true) := ⟨by decide +kernel⟩
private def c_n13w284 : PLift ((go 2 F_n13r148 (pp F_n13r148) (ps F_n13r148) 333 0 I_n13r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n147 : Ext F_n13r148 333 0 2 :=
  (runD V_n13r148.down c_n13w284.down (by decide) (by decide))

private def F_n13r149 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (331, 3)]
private def I_n13r149 : List (ℕ × ℕ) := [(0, 1), (3, 660319116121500), (660319116121502, 660319116121503), (663481198160865, 663481198160866), (663481198160868, 1323800314282365), (1323800314282367, 1323800314282368)]
private def V_n13r149 : PLift (RootOK F_n13r149 I_n13r149 = true) := ⟨by decide +kernel⟩
private def c_n13w285 : PLift ((go 2 F_n13r149 (pp F_n13r149) (ps F_n13r149) 333 0 I_n13r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n148 : Ext F_n13r149 333 0 2 :=
  (runD V_n13r149.down c_n13w285.down (by decide) (by decide))

private def c_n13w286 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 333 337 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r150 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (337, 1)]
private def I_n13r150 : List (ℕ × ℕ) := [(0, 1), (3, 6135432018), (6135432020, 6135432021), (6165588555, 6165588556), (6165588558, 12301020573), (12301020575, 12301020576)]
private def V_n13r150 : PLift (RootOK F_n13r150 I_n13r150 = true) := ⟨by decide +kernel⟩
private def c_n13w287 : PLift ((go 2 F_n13r150 (pp F_n13r150) (ps F_n13r150) 339 0 I_n13r150 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n149 : Ext F_n13r150 339 0 2 :=
  (runD V_n13r150.down c_n13w287.down (by decide) (by decide))

private def F_n13r151 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (337, 2)]
private def I_n13r151 : List (ℕ × ℕ) := [(0, 1), (3, 2067676984626), (2067676984628, 2067676984629), (2077803343035, 2077803343036), (2077803343038, 4145480327661), (4145480327663, 4145480327664)]
private def V_n13r151 : PLift (RootOK F_n13r151 I_n13r151 = true) := ⟨by decide +kernel⟩
private def c_n13w288 : PLift ((go 2 F_n13r151 (pp F_n13r151) (ps F_n13r151) 339 0 I_n13r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n150 : Ext F_n13r151 339 0 2 :=
  (runD V_n13r151.down c_n13w288.down (by decide) (by decide))

private def F_n13r152 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (337, 3)]
private def I_n13r152 : List (ℕ × ℕ) := [(0, 1), (3, 696807180213522), (696807180213524, 696807180213525), (700219726602795, 700219726602796), (700219726602798, 1397026906816317), (1397026906816319, 1397026906816320)]
private def V_n13r152 : PLift (RootOK F_n13r152 I_n13r152 = true) := ⟨by decide +kernel⟩
private def c_n13w289 : PLift ((go 2 F_n13r152 (pp F_n13r152) (ps F_n13r152) 339 0 I_n13r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n151 : Ext F_n13r152 339 0 2 :=
  (runD V_n13r152.down c_n13w289.down (by decide) (by decide))

private def c_n13w290 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 339 347 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r153 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (347, 1)]
private def I_n13r153 : List (ℕ × ℕ) := [(0, 1), (3, 6316412388), (6316412390, 6316412391), (6348543705, 6348543706), (6348543708, 12664956093), (12664956095, 12664956096)]
private def V_n13r153 : PLift (RootOK F_n13r153 I_n13r153 = true) := ⟨by decide +kernel⟩
private def c_n13w291 : PLift ((go 2 F_n13r153 (pp F_n13r153) (ps F_n13r153) 349 0 I_n13r153 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n152 : Ext F_n13r153 349 0 2 :=
  (runD V_n13r153.down c_n13w291.down (by decide) (by decide))

private def F_n13r154 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (347, 2)]
private def I_n13r154 : List (ℕ × ℕ) := [(0, 1), (3, 2191831493226), (2191831493228, 2191831493229), (2202944665635, 2202944665636), (2202944665638, 4394776158861), (4394776158863, 4394776158864)]
private def V_n13r154 : PLift (RootOK F_n13r154 I_n13r154 = true) := ⟨by decide +kernel⟩
private def c_n13w292 : PLift ((go 2 F_n13r154 (pp F_n13r154) (ps F_n13r154) 349 0 I_n13r154 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n153 : Ext F_n13r154 349 0 2 :=
  (runD V_n13r154.down c_n13w292.down (by decide) (by decide))

private def F_n13r155 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (347, 3)]
private def I_n13r155 : List (ℕ × ℕ) := [(0, 1), (3, 760565564544012), (760565564544014, 760565564544015), (764421798975345, 764421798975346), (764421798975348, 1524987363519357), (1524987363519359, 1524987363519360)]
private def V_n13r155 : PLift (RootOK F_n13r155 I_n13r155 = true) := ⟨by decide +kernel⟩
private def c_n13w293 : PLift ((go 2 F_n13r155 (pp F_n13r155) (ps F_n13r155) 349 0 I_n13r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n154 : Ext F_n13r155 349 0 2 :=
  (runD V_n13r155.down c_n13w293.down (by decide) (by decide))

private def F_n13r156 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (349, 1)]
private def I_n13r156 : List (ℕ × ℕ) := [(0, 1), (3, 6352608462), (6352608464, 6352608465), (6385134735, 6385134736), (6385134738, 12737743197), (12737743199, 12737743200)]
private def V_n13r156 : PLift (RootOK F_n13r156 I_n13r156 = true) := ⟨by decide +kernel⟩
private def c_n13w294 : PLift ((go 2 F_n13r156 (pp F_n13r156) (ps F_n13r156) 351 0 I_n13r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n155 : Ext F_n13r156 351 0 2 :=
  (runD V_n13r156.down c_n13w294.down (by decide) (by decide))

private def F_n13r157 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (349, 2)]
private def I_n13r157 : List (ℕ × ℕ) := [(0, 1), (3, 2217096747834), (2217096747836, 2217096747837), (2228412022515, 2228412022516), (2228412022518, 4445508770349), (4445508770351, 4445508770352)]
private def V_n13r157 : PLift (RootOK F_n13r157 I_n13r157 = true) := ⟨by decide +kernel⟩
private def c_n13w295 : PLift ((go 2 F_n13r157 (pp F_n13r157) (ps F_n13r157) 351 0 I_n13r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n156 : Ext F_n13r157 351 0 2 :=
  (runD V_n13r157.down c_n13w295.down (by decide) (by decide))

private def F_n13r158 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (349, 3)]
private def I_n13r158 : List (ℕ × ℕ) := [(0, 1), (3, 773766801388662), (773766801388664, 773766801388665), (777715795857735, 777715795857736), (777715795857738, 1551482597246397), (1551482597246399, 1551482597246400)]
private def V_n13r158 : PLift (RootOK F_n13r158 I_n13r158 = true) := ⟨by decide +kernel⟩
private def c_n13w296 : PLift ((go 2 F_n13r158 (pp F_n13r158) (ps F_n13r158) 351 0 I_n13r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n157 : Ext F_n13r158 351 0 2 :=
  (runD V_n13r158.down c_n13w296.down (by decide) (by decide))

private def c_n13w297 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 351 353 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r159 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (353, 1)]
private def I_n13r159 : List (ℕ × ℕ) := [(0, 1), (3, 6425000610), (6425000612, 6425000613), (6458316795, 6458316796), (6458316798, 12883317405), (12883317407, 12883317408)]
private def V_n13r159 : PLift (RootOK F_n13r159 I_n13r159 = true) := ⟨by decide +kernel⟩
private def c_n13w298 : PLift ((go 2 F_n13r159 (pp F_n13r159) (ps F_n13r159) 355 0 I_n13r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n158 : Ext F_n13r159 355 0 2 :=
  (runD V_n13r159.down c_n13w298.down (by decide) (by decide))

private def F_n13r160 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (353, 2)]
private def I_n13r160 : List (ℕ × ℕ) := [(0, 1), (3, 2268061609938), (2268061609940, 2268061609941), (2279785828635, 2279785828636), (2279785828638, 4547847438573), (4547847438575, 4547847438576)]
private def V_n13r160 : PLift (RootOK F_n13r160 I_n13r160 = true) := ⟨by decide +kernel⟩
private def c_n13w299 : PLift ((go 2 F_n13r160 (pp F_n13r160) (ps F_n13r160) 355 0 I_n13r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n159 : Ext F_n13r160 355 0 2 :=
  (runD V_n13r160.down c_n13w299.down (by decide) (by decide))

private def F_n13r161 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (353, 3)]
private def I_n13r161 : List (ℕ × ℕ) := [(0, 1), (3, 800625784702722), (800625784702724, 800625784702725), (804764397508155, 804764397508156), (804764397508158, 1605390182210877), (1605390182210879, 1605390182210880)]
private def V_n13r161 : PLift (RootOK F_n13r161 I_n13r161 = true) := ⟨by decide +kernel⟩
private def c_n13w300 : PLift ((go 2 F_n13r161 (pp F_n13r161) (ps F_n13r161) 355 0 I_n13r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n160 : Ext F_n13r161 355 0 2 :=
  (runD V_n13r161.down c_n13w300.down (by decide) (by decide))

private def c_n13w301 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 355 359 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r162 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (359, 1)]
private def I_n13r162 : List (ℕ × ℕ) := [(0, 1), (3, 6533588832), (6533588834, 6533588835), (6568089885, 6568089886), (6568089888, 13101678717), (13101678719, 13101678720)]
private def V_n13r162 : PLift (RootOK F_n13r162 I_n13r162 = true) := ⟨by decide +kernel⟩
private def c_n13w302 : PLift ((go 2 F_n13r162 (pp F_n13r162) (ps F_n13r162) 361 0 I_n13r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n161 : Ext F_n13r162 361 0 2 :=
  (runD V_n13r162.down c_n13w302.down (by decide) (by decide))

private def F_n13r163 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (359, 2)]
private def I_n13r163 : List (ℕ × ℕ) := [(0, 1), (3, 2345594785314), (2345594785316, 2345594785317), (2357944268715, 2357944268716), (2357944268718, 4703539054029), (4703539054031, 4703539054032)]
private def V_n13r163 : PLift (RootOK F_n13r163 I_n13r163 = true) := ⟨by decide +kernel⟩
private def c_n13w303 : PLift ((go 2 F_n13r163 (pp F_n13r163) (ps F_n13r163) 361 0 I_n13r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n162 : Ext F_n13r163 361 0 2 :=
  (runD V_n13r163.down c_n13w303.down (by decide) (by decide))

private def F_n13r164 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (359, 3)]
private def I_n13r164 : List (ℕ × ℕ) := [(0, 1), (3, 842068564322352), (842068564322354, 842068564322355), (846501992468685, 846501992468686), (846501992468688, 1688570556791037), (1688570556791039, 1688570556791040)]
private def V_n13r164 : PLift (RootOK F_n13r164 I_n13r164 = true) := ⟨by decide +kernel⟩
private def c_n13w304 : PLift ((go 2 F_n13r164 (pp F_n13r164) (ps F_n13r164) 361 0 I_n13r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n163 : Ext F_n13r164 361 0 2 :=
  (runD V_n13r164.down c_n13w304.down (by decide) (by decide))

private def c_n13w305 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 361 367 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r165 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (367, 1)]
private def I_n13r165 : List (ℕ × ℕ) := [(0, 1), (3, 6678373128), (6678373130, 6678373131), (6714454005, 6714454006), (6714454008, 13392827133), (13392827135, 13392827136)]
private def V_n13r165 : PLift (RootOK F_n13r165 I_n13r165 = true) := ⟨by decide +kernel⟩
private def c_n13w306 : PLift ((go 2 F_n13r165 (pp F_n13r165) (ps F_n13r165) 369 0 I_n13r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n164 : Ext F_n13r165 369 0 2 :=
  (runD V_n13r165.down c_n13w306.down (by decide) (by decide))

private def F_n13r166 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (367, 2)]
private def I_n13r166 : List (ℕ × ℕ) := [(0, 1), (3, 2450999332626), (2450999332628, 2450999332629), (2464204619835, 2464204619836), (2464204619838, 4915203952461), (4915203952463, 4915203952464)]
private def V_n13r166 : PLift (RootOK F_n13r166 I_n13r166 = true) := ⟨by decide +kernel⟩
private def c_n13w307 : PLift ((go 2 F_n13r166 (pp F_n13r166) (ps F_n13r166) 369 0 I_n13r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n165 : Ext F_n13r166 369 0 2 :=
  (runD V_n13r166.down c_n13w307.down (by decide) (by decide))

private def F_n13r167 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (367, 3)]
private def I_n13r167 : List (ℕ × ℕ) := [(0, 1), (3, 899516791468392), (899516791468394, 899516791468395), (904363095479445, 904363095479446), (904363095479448, 1803879886947837), (1803879886947839, 1803879886947840)]
private def V_n13r167 : PLift (RootOK F_n13r167 I_n13r167 = true) := ⟨by decide +kernel⟩
private def c_n13w308 : PLift ((go 2 F_n13r167 (pp F_n13r167) (ps F_n13r167) 369 0 I_n13r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n166 : Ext F_n13r167 369 0 2 :=
  (runD V_n13r167.down c_n13w308.down (by decide) (by decide))

private def c_n13w309 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 369 373 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r168 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (373, 1)]
private def I_n13r168 : List (ℕ × ℕ) := [(0, 1), (3, 6786961350), (6786961352, 6786961353), (6824227095, 6824227096), (6824227098, 13611188445), (13611188447, 13611188448)]
private def V_n13r168 : PLift (RootOK F_n13r168 I_n13r168 = true) := ⟨by decide +kernel⟩
private def c_n13w310 : PLift ((go 2 F_n13r168 (pp F_n13r168) (ps F_n13r168) 375 0 I_n13r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n167 : Ext F_n13r168 375 0 2 :=
  (runD V_n13r168.down c_n13w310.down (by decide) (by decide))

private def F_n13r169 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (373, 2)]
private def I_n13r169 : List (ℕ × ℕ) := [(0, 1), (3, 2531572978218), (2531572978220, 2531572978221), (2545436706435, 2545436706436), (2545436706438, 5077009684653), (5077009684655, 5077009684656)]
private def V_n13r169 : PLift (RootOK F_n13r169 I_n13r169 = true) := ⟨by decide +kernel⟩
private def c_n13w311 : PLift ((go 2 F_n13r169 (pp F_n13r169) (ps F_n13r169) 375 0 I_n13r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n168 : Ext F_n13r169 375 0 2 :=
  (runD V_n13r169.down c_n13w311.down (by decide) (by decide))

private def F_n13r170 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (373, 3)]
private def I_n13r170 : List (ℕ × ℕ) := [(0, 1), (3, 944276757269982), (944276757269984, 944276757269985), (949447891500255, 949447891500256), (949447891500258, 1893724648770237), (1893724648770239, 1893724648770240)]
private def V_n13r170 : PLift (RootOK F_n13r170 I_n13r170 = true) := ⟨by decide +kernel⟩
private def c_n13w312 : PLift ((go 2 F_n13r170 (pp F_n13r170) (ps F_n13r170) 375 0 I_n13r170 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n169 : Ext F_n13r170 375 0 2 :=
  (runD V_n13r170.down c_n13w312.down (by decide) (by decide))

private def c_n13w313 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 375 379 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r171 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (379, 1)]
private def I_n13r171 : List (ℕ × ℕ) := [(0, 1), (3, 6895549572), (6895549574, 6895549575), (6934000185, 6934000186), (6934000188, 13829549757), (13829549759, 13829549760)]
private def V_n13r171 : PLift (RootOK F_n13r171 I_n13r171 = true) := ⟨by decide +kernel⟩
private def c_n13w314 : PLift ((go 2 F_n13r171 (pp F_n13r171) (ps F_n13r171) 381 0 I_n13r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n170 : Ext F_n13r171 381 0 2 :=
  (runD V_n13r171.down c_n13w314.down (by decide) (by decide))

private def F_n13r172 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (379, 2)]
private def I_n13r172 : List (ℕ × ℕ) := [(0, 1), (3, 2613449682474), (2613449682476, 2613449682477), (2627986070115, 2627986070116), (2627986070118, 5241435752589), (5241435752591, 5241435752592)]
private def V_n13r172 : PLift (RootOK F_n13r172 I_n13r172 = true) := ⟨by decide +kernel⟩
private def c_n13w315 : PLift ((go 2 F_n13r172 (pp F_n13r172) (ps F_n13r172) 381 0 I_n13r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n171 : Ext F_n13r172 381 0 2 :=
  (runD V_n13r172.down c_n13w315.down (by decide) (by decide))

private def F_n13r173 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (379, 3)]
private def I_n13r173 : List (ℕ × ℕ) := [(0, 1), (3, 990497466052332), (990497466052334, 990497466052335), (996006720573585, 996006720573586), (996006720573588, 1986504186625917), (1986504186625919, 1986504186625920)]
private def V_n13r173 : PLift (RootOK F_n13r173 I_n13r173 = true) := ⟨by decide +kernel⟩
private def c_n13w316 : PLift ((go 2 F_n13r173 (pp F_n13r173) (ps F_n13r173) 381 0 I_n13r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n172 : Ext F_n13r173 381 0 2 :=
  (runD V_n13r173.down c_n13w316.down (by decide) (by decide))

private def c_n13w317 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 381 383 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r174 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (383, 1)]
private def I_n13r174 : List (ℕ × ℕ) := [(0, 1), (3, 6967941720), (6967941722, 6967941723), (7007182245, 7007182246), (7007182248, 13975123965), (13975123967, 13975123968)]
private def V_n13r174 : PLift (RootOK F_n13r174 I_n13r174 = true) := ⟨by decide +kernel⟩
private def c_n13w318 : PLift ((go 2 F_n13r174 (pp F_n13r174) (ps F_n13r174) 385 0 I_n13r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n173 : Ext F_n13r174 385 0 2 :=
  (runD V_n13r174.down c_n13w318.down (by decide) (by decide))

private def F_n13r175 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (383, 2)]
private def I_n13r175 : List (ℕ × ℕ) := [(0, 1), (3, 2668758073458), (2668758073460, 2668758073461), (2683750799835, 2683750799836), (2683750799838, 5352508873293), (5352508873295, 5352508873296)]
private def V_n13r175 : PLift (RootOK F_n13r175 I_n13r175 = true) := ⟨by decide +kernel⟩
private def c_n13w319 : PLift ((go 2 F_n13r175 (pp F_n13r175) (ps F_n13r175) 385 0 I_n13r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n174 : Ext F_n13r175 385 0 2 :=
  (runD V_n13r175.down c_n13w319.down (by decide) (by decide))

private def F_n13r176 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (383, 3)]
private def I_n13r176 : List (ℕ × ℕ) := [(0, 1), (3, 1022134378529112), (1022134378529114, 1022134378529115), (1027876556336805, 1027876556336806), (1027876556336808, 2050010934865917), (2050010934865919, 2050010934865920)]
private def V_n13r176 : PLift (RootOK F_n13r176 I_n13r176 = true) := ⟨by decide +kernel⟩
private def c_n13w320 : PLift ((go 2 F_n13r176 (pp F_n13r176) (ps F_n13r176) 385 0 I_n13r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n175 : Ext F_n13r176 385 0 2 :=
  (runD V_n13r176.down c_n13w320.down (by decide) (by decide))

private def c_n13w321 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 385 389 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r177 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (389, 1)]
private def I_n13r177 : List (ℕ × ℕ) := [(0, 1), (3, 7076529942), (7076529944, 7076529945), (7116955335, 7116955336), (7116955338, 14193485277), (14193485279, 14193485280)]
private def V_n13r177 : PLift (RootOK F_n13r177 I_n13r177 = true) := ⟨by decide +kernel⟩
private def c_n13w322 : PLift ((go 2 F_n13r177 (pp F_n13r177) (ps F_n13r177) 391 0 I_n13r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n176 : Ext F_n13r177 391 0 2 :=
  (runD V_n13r177.down c_n13w322.down (by decide) (by decide))

private def F_n13r178 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (389, 2)]
private def I_n13r178 : List (ℕ × ℕ) := [(0, 1), (3, 2752806542154), (2752806542156, 2752806542157), (2768495625315, 2768495625316), (2768495625318, 5521302167469), (5521302167471, 5521302167472)]
private def V_n13r178 : PLift (RootOK F_n13r178 I_n13r178 = true) := ⟨by decide +kernel⟩
private def c_n13w323 : PLift ((go 2 F_n13r178 (pp F_n13r178) (ps F_n13r178) 391 0 I_n13r178 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n177 : Ext F_n13r178 391 0 2 :=
  (runD V_n13r178.down c_n13w323.down (by decide) (by decide))

private def F_n13r179 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (389, 3)]
private def I_n13r179 : List (ℕ × ℕ) := [(0, 1), (3, 1070841781292622), (1070841781292624, 1070841781292625), (1076944798247535, 1076944798247536), (1076944798247538, 2147786579540157), (2147786579540159, 2147786579540160)]
private def V_n13r179 : PLift (RootOK F_n13r179 I_n13r179 = true) := ⟨by decide +kernel⟩
private def c_n13w324 : PLift ((go 2 F_n13r179 (pp F_n13r179) (ps F_n13r179) 391 0 I_n13r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n178 : Ext F_n13r179 391 0 2 :=
  (runD V_n13r179.down c_n13w324.down (by decide) (by decide))

private def c_n13w325 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 391 397 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r180 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (397, 1)]
private def I_n13r180 : List (ℕ × ℕ) := [(0, 1), (3, 7221314238), (7221314240, 7221314241), (7263319455, 7263319456), (7263319458, 14484633693), (14484633695, 14484633696)]
private def V_n13r180 : PLift (RootOK F_n13r180 I_n13r180 = true) := ⟨by decide +kernel⟩
private def c_n13w326 : PLift ((go 2 F_n13r180 (pp F_n13r180) (ps F_n13r180) 399 0 I_n13r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n179 : Ext F_n13r180 399 0 2 :=
  (runD V_n13r180.down c_n13w326.down (by decide) (by decide))

private def F_n13r181 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (397, 2)]
private def I_n13r181 : List (ℕ × ℕ) := [(0, 1), (3, 2866898147226), (2866898147228, 2866898147229), (2883537823635, 2883537823636), (2883537823638, 5750435970861), (5750435970863, 5750435970864)]
private def V_n13r181 : PLift (RootOK F_n13r181 I_n13r181 = true) := ⟨by decide +kernel⟩
private def c_n13w327 : PLift ((go 2 F_n13r181 (pp F_n13r181) (ps F_n13r181) 399 0 I_n13r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n180 : Ext F_n13r181 399 0 2 :=
  (runD V_n13r181.down c_n13w327.down (by decide) (by decide))

private def F_n13r182 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (397, 3)]
private def I_n13r182 : List (ℕ × ℕ) := [(0, 1), (3, 1138158600843462), (1138158600843464, 1138158600843465), (1144764515983095, 1144764515983096), (1144764515983098, 2282923116826557), (2282923116826559, 2282923116826560)]
private def V_n13r182 : PLift (RootOK F_n13r182 I_n13r182 = true) := ⟨by decide +kernel⟩
private def c_n13w328 : PLift ((go 2 F_n13r182 (pp F_n13r182) (ps F_n13r182) 399 0 I_n13r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n181 : Ext F_n13r182 399 0 2 :=
  (runD V_n13r182.down c_n13w328.down (by decide) (by decide))

private def c_n13w329 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 399 401 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r183 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (401, 1)]
private def I_n13r183 : List (ℕ × ℕ) := [(0, 1), (3, 7293706386), (7293706388, 7293706389), (7336501515, 7336501516), (7336501518, 14630207901), (14630207903, 14630207904)]
private def V_n13r183 : PLift (RootOK F_n13r183 I_n13r183 = true) := ⟨by decide +kernel⟩
private def c_n13w330 : PLift ((go 2 F_n13r183 (pp F_n13r183) (ps F_n13r183) 403 0 I_n13r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n182 : Ext F_n13r183 403 0 2 :=
  (runD V_n13r183.down c_n13w330.down (by decide) (by decide))

private def F_n13r184 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (401, 2)]
private def I_n13r184 : List (ℕ × ℕ) := [(0, 1), (3, 2924812655538), (2924812655540, 2924812655541), (2941937107515, 2941937107516), (2941937107518, 5866749763053), (5866749763055, 5866749763056)]
private def V_n13r184 : PLift (RootOK F_n13r184 I_n13r184 = true) := ⟨by decide +kernel⟩
private def c_n13w331 : PLift ((go 2 F_n13r184 (pp F_n13r184) (ps F_n13r184) 403 0 I_n13r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n183 : Ext F_n13r184 403 0 2 :=
  (runD V_n13r184.down c_n13w331.down (by decide) (by decide))

private def F_n13r185 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (401, 3)]
private def I_n13r185 : List (ℕ × ℕ) := [(0, 1), (3, 1172849911265490), (1172849911265492, 1172849911265493), (1179716780113515, 1179716780113516), (1179716780113518, 2352566691379005), (2352566691379007, 2352566691379008)]
private def V_n13r185 : PLift (RootOK F_n13r185 I_n13r185 = true) := ⟨by decide +kernel⟩
private def c_n13w332 : PLift ((go 2 F_n13r185 (pp F_n13r185) (ps F_n13r185) 403 0 I_n13r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n184 : Ext F_n13r185 403 0 2 :=
  (runD V_n13r185.down c_n13w332.down (by decide) (by decide))

private def c_n13w333 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 403 409 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r186 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (409, 1)]
private def I_n13r186 : List (ℕ × ℕ) := [(0, 1), (3, 7438490682), (7438490684, 7438490685), (7482865635, 7482865636), (7482865638, 14921356317), (14921356319, 14921356320)]
private def V_n13r186 : PLift (RootOK F_n13r186 I_n13r186 = true) := ⟨by decide +kernel⟩
private def c_n13w334 : PLift ((go 2 F_n13r186 (pp F_n13r186) (ps F_n13r186) 411 0 I_n13r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n185 : Ext F_n13r186 411 0 2 :=
  (runD V_n13r186.down c_n13w334.down (by decide) (by decide))

private def F_n13r187 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (409, 2)]
private def I_n13r187 : List (ℕ × ℕ) := [(0, 1), (3, 3042379083714), (3042379083716, 3042379083717), (3060492044715, 3060492044716), (3060492044718, 6102871128429), (6102871128431, 6102871128432)]
private def V_n13r187 : PLift (RootOK F_n13r187 I_n13r187 = true) := ⟨by decide +kernel⟩
private def c_n13w335 : PLift ((go 2 F_n13r187 (pp F_n13r187) (ps F_n13r187) 411 0 I_n13r187 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n186 : Ext F_n13r187 411 0 2 :=
  (runD V_n13r187.down c_n13w335.down (by decide) (by decide))

private def F_n13r188 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (409, 3)]
private def I_n13r188 : List (ℕ × ℕ) := [(0, 1), (3, 1244333081633802), (1244333081633804, 1244333081633805), (1251741246288435, 1251741246288436), (1251741246288438, 2496074327922237), (2496074327922239, 2496074327922240)]
private def V_n13r188 : PLift (RootOK F_n13r188 I_n13r188 = true) := ⟨by decide +kernel⟩
private def c_n13w336 : PLift ((go 2 F_n13r188 (pp F_n13r188) (ps F_n13r188) 411 0 I_n13r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n187 : Ext F_n13r188 411 0 2 :=
  (runD V_n13r188.down c_n13w336.down (by decide) (by decide))

private def c_n13w337 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 411 419 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r189 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (419, 1)]
private def I_n13r189 : List (ℕ × ℕ) := [(0, 1), (3, 7619471052), (7619471054, 7619471055), (7665820785, 7665820786), (7665820788, 15285291837), (15285291839, 15285291840)]
private def V_n13r189 : PLift (RootOK F_n13r189 I_n13r189 = true) := ⟨by decide +kernel⟩
private def c_n13w338 : PLift ((go 2 F_n13r189 (pp F_n13r189) (ps F_n13r189) 421 0 I_n13r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n188 : Ext F_n13r189 421 0 2 :=
  (runD V_n13r189.down c_n13w338.down (by decide) (by decide))

private def F_n13r190 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (419, 2)]
private def I_n13r190 : List (ℕ × ℕ) := [(0, 1), (3, 3192594765594), (3192594765596, 3192594765597), (3211978908915, 3211978908916), (3211978908918, 6404573674509), (6404573674511, 6404573674512)]
private def V_n13r190 : PLift (RootOK F_n13r190 I_n13r190 = true) := ⟨by decide +kernel⟩
private def c_n13w339 : PLift ((go 2 F_n13r190 (pp F_n13r190) (ps F_n13r190) 421 0 I_n13r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n189 : Ext F_n13r190 421 0 2 :=
  (runD V_n13r190.down c_n13w339.down (by decide) (by decide))

private def F_n13r191 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (419, 3)]
private def I_n13r191 : List (ℕ × ℕ) := [(0, 1), (3, 1337697243178692), (1337697243178694, 1337697243178695), (1345819162835385, 1345819162835386), (1345819162835388, 2683516406014077), (2683516406014079, 2683516406014080)]
private def V_n13r191 : PLift (RootOK F_n13r191 I_n13r191 = true) := ⟨by decide +kernel⟩
private def c_n13w340 : PLift ((go 2 F_n13r191 (pp F_n13r191) (ps F_n13r191) 421 0 I_n13r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n190 : Ext F_n13r191 421 0 2 :=
  (runD V_n13r191.down c_n13w340.down (by decide) (by decide))

private def F_n13r192 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (421, 1)]
private def I_n13r192 : List (ℕ × ℕ) := [(0, 1), (3, 7655667126), (7655667128, 7655667129), (7702411815, 7702411816), (7702411818, 15358078941), (15358078943, 15358078944)]
private def V_n13r192 : PLift (RootOK F_n13r192 I_n13r192 = true) := ⟨by decide +kernel⟩
private def c_n13w341 : PLift ((go 2 F_n13r192 (pp F_n13r192) (ps F_n13r192) 423 0 I_n13r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n191 : Ext F_n13r192 423 0 2 :=
  (runD V_n13r192.down c_n13w341.down (by decide) (by decide))

private def F_n13r193 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (421, 2)]
private def I_n13r193 : List (ℕ × ℕ) := [(0, 1), (3, 3223072254858), (3223072254860, 3223072254861), (3242715374115, 3242715374116), (3242715374118, 6465787628973), (6465787628975, 6465787628976)]
private def V_n13r193 : PLift (RootOK F_n13r193 I_n13r193 = true) := ⟨by decide +kernel⟩
private def c_n13w342 : PLift ((go 2 F_n13r193 (pp F_n13r193) (ps F_n13r193) 423 0 I_n13r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n192 : Ext F_n13r193 423 0 2 :=
  (runD V_n13r193.down c_n13w342.down (by decide) (by decide))

private def F_n13r194 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (421, 3)]
private def I_n13r194 : List (ℕ × ℕ) := [(0, 1), (3, 1356913455690030), (1356913455690032, 1356913455690033), (1365183172502415, 1365183172502416), (1365183172502418, 2722096628192445), (2722096628192447, 2722096628192448)]
private def V_n13r194 : PLift (RootOK F_n13r194 I_n13r194 = true) := ⟨by decide +kernel⟩
private def c_n13w343 : PLift ((go 2 F_n13r194 (pp F_n13r194) (ps F_n13r194) 423 0 I_n13r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n193 : Ext F_n13r194 423 0 2 :=
  (runD V_n13r194.down c_n13w343.down (by decide) (by decide))

private def c_n13w344 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 423 431 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r195 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (431, 1)]
private def I_n13r195 : List (ℕ × ℕ) := [(0, 1), (3, 7836647496), (7836647498, 7836647499), (7885366965, 7885366966), (7885366968, 15722014461), (15722014463, 15722014464)]
private def V_n13r195 : PLift (RootOK F_n13r195 I_n13r195 = true) := ⟨by decide +kernel⟩
private def c_n13w345 : PLift ((go 2 F_n13r195 (pp F_n13r195) (ps F_n13r195) 433 0 I_n13r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n194 : Ext F_n13r195 433 0 2 :=
  (runD V_n13r195.down c_n13w345.down (by decide) (by decide))

private def F_n13r196 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (431, 2)]
private def I_n13r196 : List (ℕ × ℕ) := [(0, 1), (3, 3377631465618), (3377631465620, 3377631465621), (3398593161915, 3398593161916), (3398593161918, 6776224627533), (6776224627535, 6776224627536)]
private def V_n13r196 : PLift (RootOK F_n13r196 I_n13r196 = true) := ⟨by decide +kernel⟩
private def c_n13w346 : PLift ((go 2 F_n13r196 (pp F_n13r196) (ps F_n13r196) 433 0 I_n13r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n195 : Ext F_n13r196 433 0 2 :=
  (runD V_n13r196.down c_n13w346.down (by decide) (by decide))

private def F_n13r197 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 2), (431, 3)]
private def I_n13r197 : List (ℕ × ℕ) := [(0, 1), (3, 1455759198076200), (1455759198076202, 1455759198076203), (1464793652785365, 1464793652785366), (1464793652785368, 2920552850861565), (2920552850861567, 2920552850861568)]
private def V_n13r197 : PLift (RootOK F_n13r197 I_n13r197 = true) := ⟨by decide +kernel⟩
private def c_n13w347 : PLift ((go 2 F_n13r197 (pp F_n13r197) (ps F_n13r197) 433 0 I_n13r197 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n196 : Ext F_n13r197 433 0 2 :=
  (runD V_n13r197.down c_n13w347.down (by decide) (by decide))

private def c_n13w348 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 433 437 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w349 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 437 443 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w350 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 443 449 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w351 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 449 457 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w352 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 457 461 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w353 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 461 463 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w354 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 463 467 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w355 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 467 479 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w356 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 479 487 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w357 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 487 499 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w358 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 499 509 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w359 : PLift ((go 3 F_n13r107 (pp F_n13r107) (ps F_n13r107) 509 0 I_n13r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n197 : Ext F_n13r107 243 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n13r107.down c_n13w233.down (by decide) (by decide)) (ext_peel (p := 251) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n107, n13n108, n13n109]) (by decide))) (ext_split (runD V_n13r107.down c_n13w237.down (by decide) (by decide)) (ext_peel (p := 257) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n110, n13n111, n13n112]) (by decide)))) (ext_split (ext_split (runD V_n13r107.down c_n13w241.down (by decide) (by decide)) (ext_peel (p := 263) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n113, n13n114, n13n115]) (by decide))) (ext_split (runD V_n13r107.down c_n13w245.down (by decide) (by decide)) (ext_peel (p := 269) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n116, n13n117, n13n118]) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 271) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n119, n13n120, n13n121]) (by decide)) (runD V_n13r107.down c_n13w252.down (by decide) (by decide))) (ext_split (ext_peel (p := 277) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n122, n13n123, n13n124]) (by decide)) (runD V_n13r107.down c_n13w256.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 281) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n125, n13n126, n13n127]) (by decide)) (ext_peel (p := 283) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n128, n13n129, n13n130]) (by decide))) (ext_split (runD V_n13r107.down c_n13w263.down (by decide) (by decide)) (ext_peel (p := 293) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n131, n13n132, n13n133]) (by decide)))))) (ext_split (ext_split (ext_split (ext_split (runD V_n13r107.down c_n13w267.down (by decide) (by decide)) (ext_peel (p := 307) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n134, n13n135, n13n136]) (by decide))) (ext_split (runD V_n13r107.down c_n13w271.down (by decide) (by decide)) (ext_peel (p := 311) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n137, n13n138, n13n139]) (by decide)))) (ext_split (ext_split (ext_peel (p := 313) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n140, n13n141, n13n142]) (by decide)) (runD V_n13r107.down c_n13w278.down (by decide) (by decide))) (ext_split (ext_peel (p := 317) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n143, n13n144, n13n145]) (by decide)) (runD V_n13r107.down c_n13w282.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 331) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n146, n13n147, n13n148]) (by decide)) (runD V_n13r107.down c_n13w286.down (by decide) (by decide))) (ext_split (ext_peel (p := 337) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n149, n13n150, n13n151]) (by decide)) (runD V_n13r107.down c_n13w290.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 347) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n152, n13n153, n13n154]) (by decide)) (ext_peel (p := 349) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n155, n13n156, n13n157]) (by decide))) (ext_split (runD V_n13r107.down c_n13w297.down (by decide) (by decide)) (ext_split (ext_peel (p := 353) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n158, n13n159, n13n160]) (by decide)) (runD V_n13r107.down c_n13w301.down (by decide) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 359) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n161, n13n162, n13n163]) (by decide)) (runD V_n13r107.down c_n13w305.down (by decide) (by decide))) (ext_split (ext_peel (p := 367) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n164, n13n165, n13n166]) (by decide)) (runD V_n13r107.down c_n13w309.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 373) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n167, n13n168, n13n169]) (by decide)) (runD V_n13r107.down c_n13w313.down (by decide) (by decide))) (ext_split (ext_peel (p := 379) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n170, n13n171, n13n172]) (by decide)) (runD V_n13r107.down c_n13w317.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 383) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n173, n13n174, n13n175]) (by decide)) (runD V_n13r107.down c_n13w321.down (by decide) (by decide))) (ext_split (ext_peel (p := 389) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n176, n13n177, n13n178]) (by decide)) (runD V_n13r107.down c_n13w325.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 397) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n179, n13n180, n13n181]) (by decide)) (runD V_n13r107.down c_n13w329.down (by decide) (by decide))) (ext_split (ext_peel (p := 401) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n182, n13n183, n13n184]) (by decide)) (ext_split (runD V_n13r107.down c_n13w333.down (by decide) (by decide)) (ext_peel (p := 409) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n185, n13n186, n13n187]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n13r107.down c_n13w337.down (by decide) (by decide)) (ext_peel (p := 419) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n188, n13n189, n13n190]) (by decide))) (ext_split (ext_peel (p := 421) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n191, n13n192, n13n193]) (by decide)) (runD V_n13r107.down c_n13w344.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 431) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n194, n13n195, n13n196]) (by decide)) (runD V_n13r107.down c_n13w348.down (by decide) (by decide))) (ext_split (runD V_n13r107.down c_n13w349.down (by decide) (by decide)) (runD V_n13r107.down c_n13w350.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n13r107.down c_n13w351.down (by decide) (by decide)) (runD V_n13r107.down c_n13w352.down (by decide) (by decide))) (ext_split (runD V_n13r107.down c_n13w353.down (by decide) (by decide)) (runD V_n13r107.down c_n13w354.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n13r107.down c_n13w355.down (by decide) (by decide)) (runD V_n13r107.down c_n13w356.down (by decide) (by decide))) (ext_split (runD V_n13r107.down c_n13w357.down (by decide) (by decide)) (ext_split (runD V_n13r107.down c_n13w358.down (by decide) (by decide)) (runD V_n13r107.down c_n13w359.down (by decide) (by decide)))))))))

private def F_n13r198 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3)]
private def I_n13r198 : List (ℕ × ℕ) := [(0, 1), (3, 4361627538), (4361627540, 4361627541), (4409219115, 4409219116), (4409219118, 8770846653), (8770846655, 8770846656)]
private def V_n13r198 : PLift (RootOK F_n13r198 I_n13r198 = true) := ⟨by decide +kernel⟩
private def c_n13w360 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 243 251 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r199 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (251, 1)]
private def I_n13r199 : List (ℕ × ℕ) := [(0, 1), (3, 1103539359444), (1103539359446, 1103539359447), (1106713997865, 1106713997866), (1106713997868, 2210253357309), (2210253357311, 2210253357312)]
private def V_n13r199 : PLift (RootOK F_n13r199 I_n13r199 = true) := ⟨by decide +kernel⟩
private def c_n13w361 : PLift ((go 2 F_n13r199 (pp F_n13r199) (ps F_n13r199) 253 0 I_n13r199 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n198 : Ext F_n13r199 253 0 2 :=
  (runD V_n13r199.down c_n13w361.down (by decide) (by decide))

private def F_n13r200 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (251, 2)]
private def I_n13r200 : List (ℕ × ℕ) := [(0, 1), (3, 276997150067850), (276997150067852, 276997150067853), (277785213464115, 277785213464116), (277785213464118, 554782363531965), (554782363531967, 554782363531968)]
private def V_n13r200 : PLift (RootOK F_n13r200 I_n13r200 = true) := ⟨by decide +kernel⟩
private def c_n13w362 : PLift ((go 2 F_n13r200 (pp F_n13r200) (ps F_n13r200) 253 0 I_n13r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n199 : Ext F_n13r200 253 0 2 :=
  (runD V_n13r200.down c_n13w362.down (by decide) (by decide))

private def c_n13w363 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 253 257 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r201 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (257, 1)]
private def I_n13r201 : List (ℕ × ℕ) := [(0, 1), (3, 1129709124690), (1129709124692, 1129709124693), (1133169312555, 1133169312556), (1133169312558, 2262878437245), (2262878437247, 2262878437248)]
private def V_n13r201 : PLift (RootOK F_n13r201 I_n13r201 = true) := ⟨by decide +kernel⟩
private def c_n13w364 : PLift ((go 2 F_n13r201 (pp F_n13r201) (ps F_n13r201) 259 0 I_n13r201 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n200 : Ext F_n13r201 259 0 2 :=
  (runD V_n13r201.down c_n13w364.down (by decide) (by decide))

private def F_n13r202 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (257, 2)]
private def I_n13r202 : List (ℕ × ℕ) := [(0, 1), (3, 290344015892754), (290344015892756, 290344015892757), (291224513326635, 291224513326636), (291224513326638, 581568529219389), (581568529219391, 581568529219392)]
private def V_n13r202 : PLift (RootOK F_n13r202 I_n13r202 = true) := ⟨by decide +kernel⟩
private def c_n13w365 : PLift ((go 2 F_n13r202 (pp F_n13r202) (ps F_n13r202) 259 0 I_n13r202 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n201 : Ext F_n13r202 259 0 2 :=
  (runD V_n13r202.down c_n13w365.down (by decide) (by decide))

private def c_n13w366 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 259 263 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r203 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (263, 1)]
private def I_n13r203 : List (ℕ × ℕ) := [(0, 1), (3, 1155878889936), (1155878889938, 1155878889939), (1159624627245, 1159624627246), (1159624627248, 2315503517181), (2315503517183, 2315503517184)]
private def V_n13r203 : PLift (RootOK F_n13r203 I_n13r203 = true) := ⟨by decide +kernel⟩
private def c_n13w367 : PLift ((go 2 F_n13r203 (pp F_n13r203) (ps F_n13r203) 265 0 I_n13r203 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n202 : Ext F_n13r203 265 0 2 :=
  (runD V_n13r203.down c_n13w367.down (by decide) (by decide))

private def F_n13r204 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (263, 2)]
private def I_n13r204 : List (ℕ × ℕ) := [(0, 1), (3, 304004918900610), (304004918900612, 304004918900613), (304981276965435, 304981276965436), (304981276965438, 608986195866045), (608986195866047, 608986195866048)]
private def V_n13r204 : PLift (RootOK F_n13r204 I_n13r204 = true) := ⟨by decide +kernel⟩
private def c_n13w368 : PLift ((go 2 F_n13r204 (pp F_n13r204) (ps F_n13r204) 265 0 I_n13r204 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n203 : Ext F_n13r204 265 0 2 :=
  (runD V_n13r204.down c_n13w368.down (by decide) (by decide))

private def c_n13w369 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 265 269 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r205 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (269, 1)]
private def I_n13r205 : List (ℕ × ℕ) := [(0, 1), (3, 1182048655182), (1182048655184, 1182048655185), (1186079941935, 1186079941936), (1186079941938, 2368128597117), (2368128597119, 2368128597120)]
private def V_n13r205 : PLift (RootOK F_n13r205 I_n13r205 = true) := ⟨by decide +kernel⟩
private def c_n13w370 : PLift ((go 2 F_n13r205 (pp F_n13r205) (ps F_n13r205) 271 0 I_n13r205 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n204 : Ext F_n13r205 271 0 2 :=
  (runD V_n13r205.down c_n13w370.down (by decide) (by decide))

private def F_n13r206 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (269, 2)]
private def I_n13r206 : List (ℕ × ℕ) := [(0, 1), (3, 317979859091418), (317979859091420, 317979859091421), (319055504380515, 319055504380516), (319055504380518, 637035363471933), (637035363471935, 637035363471936)]
private def V_n13r206 : PLift (RootOK F_n13r206 I_n13r206 = true) := ⟨by decide +kernel⟩
private def c_n13w371 : PLift ((go 2 F_n13r206 (pp F_n13r206) (ps F_n13r206) 271 0 I_n13r206 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n205 : Ext F_n13r206 271 0 2 :=
  (runD V_n13r206.down c_n13w371.down (by decide) (by decide))

private def F_n13r207 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (271, 1)]
private def I_n13r207 : List (ℕ × ℕ) := [(0, 1), (3, 1190771910264), (1190771910266, 1190771910267), (1194898380165, 1194898380166), (1194898380168, 2385670290429), (2385670290431, 2385670290432)]
private def V_n13r207 : PLift (RootOK F_n13r207 I_n13r207 = true) := ⟨by decide +kernel⟩
private def c_n13w372 : PLift ((go 2 F_n13r207 (pp F_n13r207) (ps F_n13r207) 273 0 I_n13r207 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n206 : Ext F_n13r207 273 0 2 :=
  (runD V_n13r207.down c_n13w372.down (by decide) (by decide))

private def F_n13r208 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (271, 2)]
private def I_n13r208 : List (ℕ × ℕ) := [(0, 1), (3, 322707958529010), (322707958529012, 322707958529013), (323817461024715, 323817461024716), (323817461024718, 646525419553725), (646525419553727, 646525419553728)]
private def V_n13r208 : PLift (RootOK F_n13r208 I_n13r208 = true) := ⟨by decide +kernel⟩
private def c_n13w373 : PLift ((go 2 F_n13r208 (pp F_n13r208) (ps F_n13r208) 273 0 I_n13r208 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n207 : Ext F_n13r208 273 0 2 :=
  (runD V_n13r208.down c_n13w373.down (by decide) (by decide))

private def c_n13w374 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 273 277 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r209 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (277, 1)]
private def I_n13r209 : List (ℕ × ℕ) := [(0, 1), (3, 1216941675510), (1216941675512, 1216941675513), (1221353694855, 1221353694856), (1221353694858, 2438295370365), (2438295370367, 2438295370368)]
private def V_n13r209 : PLift (RootOK F_n13r209 I_n13r209 = true) := ⟨by decide +kernel⟩
private def c_n13w375 : PLift ((go 2 F_n13r209 (pp F_n13r209) (ps F_n13r209) 279 0 I_n13r209 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n208 : Ext F_n13r209 279 0 2 :=
  (runD V_n13r209.down c_n13w375.down (by decide) (by decide))

private def F_n13r210 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (277, 2)]
private def I_n13r210 : List (ℕ × ℕ) := [(0, 1), (3, 337101614963754), (337101614963756, 337101614963757), (338314973474835, 338314973474836), (338314973474838, 675416588438589), (675416588438591, 675416588438592)]
private def V_n13r210 : PLift (RootOK F_n13r210 I_n13r210 = true) := ⟨by decide +kernel⟩
private def c_n13w376 : PLift ((go 2 F_n13r210 (pp F_n13r210) (ps F_n13r210) 279 0 I_n13r210 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n209 : Ext F_n13r210 279 0 2 :=
  (runD V_n13r210.down c_n13w376.down (by decide) (by decide))

private def c_n13w377 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 279 281 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r211 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (281, 1)]
private def I_n13r211 : List (ℕ × ℕ) := [(0, 1), (3, 1234388185674), (1234388185676, 1234388185677), (1238990571315, 1238990571316), (1238990571318, 2473378756989), (2473378756991, 2473378756992)]
private def V_n13r211 : PLift (RootOK F_n13r211 I_n13r211 = true) := ⟨by decide +kernel⟩
private def c_n13w378 : PLift ((go 2 F_n13r211 (pp F_n13r211) (ps F_n13r211) 283 0 I_n13r211 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n210 : Ext F_n13r211 283 0 2 :=
  (runD V_n13r211.down c_n13w378.down (by decide) (by decide))

private def F_n13r212 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (281, 2)]
private def I_n13r212 : List (ℕ × ℕ) := [(0, 1), (3, 346871851021890), (346871851021892, 346871851021893), (348156350539515, 348156350539516), (348156350539518, 695028201561405), (695028201561407, 695028201561408)]
private def V_n13r212 : PLift (RootOK F_n13r212 I_n13r212 = true) := ⟨by decide +kernel⟩
private def c_n13w379 : PLift ((go 2 F_n13r212 (pp F_n13r212) (ps F_n13r212) 283 0 I_n13r212 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n211 : Ext F_n13r212 283 0 2 :=
  (runD V_n13r212.down c_n13w379.down (by decide) (by decide))

private def F_n13r213 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (283, 1)]
private def I_n13r213 : List (ℕ × ℕ) := [(0, 1), (3, 1243111440756), (1243111440758, 1243111440759), (1247809009545, 1247809009546), (1247809009548, 2490920450301), (2490920450303, 2490920450304)]
private def V_n13r213 : PLift (RootOK F_n13r213 I_n13r213 = true) := ⟨by decide +kernel⟩
private def c_n13w380 : PLift ((go 2 F_n13r213 (pp F_n13r213) (ps F_n13r213) 285 0 I_n13r213 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n212 : Ext F_n13r213 285 0 2 :=
  (runD V_n13r213.down c_n13w380.down (by decide) (by decide))

private def F_n13r214 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (283, 2)]
private def I_n13r214 : List (ℕ × ℕ) := [(0, 1), (3, 351809308581450), (351809308581452, 351809308581453), (353129949701235, 353129949701236), (353129949701238, 704939258282685), (704939258282687, 704939258282688)]
private def V_n13r214 : PLift (RootOK F_n13r214 I_n13r214 = true) := ⟨by decide +kernel⟩
private def c_n13w381 : PLift ((go 2 F_n13r214 (pp F_n13r214) (ps F_n13r214) 285 0 I_n13r214 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n213 : Ext F_n13r214 285 0 2 :=
  (runD V_n13r214.down c_n13w381.down (by decide) (by decide))

private def c_n13w382 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 285 293 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r215 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (293, 1)]
private def I_n13r215 : List (ℕ × ℕ) := [(0, 1), (3, 1286727716166), (1286727716168, 1286727716169), (1291901200695, 1291901200696), (1291901200698, 2578628916861), (2578628916863, 2578628916864)]
private def V_n13r215 : PLift (RootOK F_n13r215 I_n13r215 = true) := ⟨by decide +kernel⟩
private def c_n13w383 : PLift ((go 2 F_n13r215 (pp F_n13r215) (ps F_n13r215) 295 0 I_n13r215 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n214 : Ext F_n13r215 295 0 2 :=
  (runD V_n13r215.down c_n13w383.down (by decide) (by decide))

private def F_n13r216 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (293, 2)]
private def I_n13r216 : List (ℕ × ℕ) := [(0, 1), (3, 377019991684170), (377019991684172, 377019991684173), (378527051803635, 378527051803636), (378527051803638, 755547043487805), (755547043487807, 755547043487808)]
private def V_n13r216 : PLift (RootOK F_n13r216 I_n13r216 = true) := ⟨by decide +kernel⟩
private def c_n13w384 : PLift ((go 2 F_n13r216 (pp F_n13r216) (ps F_n13r216) 295 0 I_n13r216 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n215 : Ext F_n13r216 295 0 2 :=
  (runD V_n13r216.down c_n13w384.down (by decide) (by decide))

private def c_n13w385 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 295 307 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r217 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (307, 1)]
private def I_n13r217 : List (ℕ × ℕ) := [(0, 1), (3, 1347790501740), (1347790501742, 1347790501743), (1353630268305, 1353630268306), (1353630268308, 2701420770045), (2701420770047, 2701420770048)]
private def V_n13r217 : PLift (RootOK F_n13r217 I_n13r217 = true) := ⟨by decide +kernel⟩
private def c_n13w386 : PLift ((go 2 F_n13r217 (pp F_n13r217) (ps F_n13r217) 309 0 I_n13r217 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n216 : Ext F_n13r217 309 0 2 :=
  (runD V_n13r217.down c_n13w386.down (by decide) (by decide))

private def F_n13r218 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (307, 2)]
private def I_n13r218 : List (ℕ × ℕ) := [(0, 1), (3, 413780454881754), (413780454881756, 413780454881757), (415564492369635, 415564492369636), (415564492369638, 829344947251389), (829344947251391, 829344947251392)]
private def V_n13r218 : PLift (RootOK F_n13r218 I_n13r218 = true) := ⟨by decide +kernel⟩
private def c_n13w387 : PLift ((go 2 F_n13r218 (pp F_n13r218) (ps F_n13r218) 309 0 I_n13r218 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n217 : Ext F_n13r218 309 0 2 :=
  (runD V_n13r218.down c_n13w387.down (by decide) (by decide))

private def c_n13w388 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 309 311 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r219 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (311, 1)]
private def I_n13r219 : List (ℕ × ℕ) := [(0, 1), (3, 1365237011904), (1365237011906, 1365237011907), (1371267144765, 1371267144766), (1371267144768, 2736504156669), (2736504156671, 2736504156672)]
private def V_n13r219 : PLift (RootOK F_n13r219 I_n13r219 = true) := ⟨by decide +kernel⟩
private def c_n13w389 : PLift ((go 2 F_n13r219 (pp F_n13r219) (ps F_n13r219) 313 0 I_n13r219 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n218 : Ext F_n13r219 313 0 2 :=
  (runD V_n13r219.down c_n13w389.down (by decide) (by decide))

private def F_n13r220 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (311, 2)]
private def I_n13r220 : List (ℕ × ℕ) := [(0, 1), (3, 424597481549730), (424597481549732, 424597481549733), (426464082021915, 426464082021916), (426464082021918, 851061563571645), (851061563571647, 851061563571648)]
private def V_n13r220 : PLift (RootOK F_n13r220 I_n13r220 = true) := ⟨by decide +kernel⟩
private def c_n13w390 : PLift ((go 2 F_n13r220 (pp F_n13r220) (ps F_n13r220) 313 0 I_n13r220 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n219 : Ext F_n13r220 313 0 2 :=
  (runD V_n13r220.down c_n13w390.down (by decide) (by decide))

private def F_n13r221 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (313, 1)]
private def I_n13r221 : List (ℕ × ℕ) := [(0, 1), (3, 1373960266986), (1373960266988, 1373960266989), (1380085582995, 1380085582996), (1380085582998, 2754045849981), (2754045849983, 2754045849984)]
private def V_n13r221 : PLift (RootOK F_n13r221 I_n13r221 = true) := ⟨by decide +kernel⟩
private def c_n13w391 : PLift ((go 2 F_n13r221 (pp F_n13r221) (ps F_n13r221) 315 0 I_n13r221 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n220 : Ext F_n13r221 315 0 2 :=
  (runD V_n13r221.down c_n13w391.down (by decide) (by decide))

private def F_n13r222 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (313, 2)]
private def I_n13r222 : List (ℕ × ℕ) := [(0, 1), (3, 430058334414210), (430058334414212, 430058334414213), (431966787477435, 431966787477436), (431966787477438, 862025121891645), (862025121891647, 862025121891648)]
private def V_n13r222 : PLift (RootOK F_n13r222 I_n13r222 = true) := ⟨by decide +kernel⟩
private def c_n13w392 : PLift ((go 2 F_n13r222 (pp F_n13r222) (ps F_n13r222) 315 0 I_n13r222 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n221 : Ext F_n13r222 315 0 2 :=
  (runD V_n13r222.down c_n13w392.down (by decide) (by decide))

private def c_n13w393 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 315 317 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r223 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (317, 1)]
private def I_n13r223 : List (ℕ × ℕ) := [(0, 1), (3, 1391406777150), (1391406777152, 1391406777153), (1397722459455, 1397722459456), (1397722459458, 2789129236605), (2789129236607, 2789129236608)]
private def V_n13r223 : PLift (RootOK F_n13r223 I_n13r223 = true) := ⟨by decide +kernel⟩
private def c_n13w394 : PLift ((go 2 F_n13r223 (pp F_n13r223) (ps F_n13r223) 319 0 I_n13r223 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n222 : Ext F_n13r223 319 0 2 :=
  (runD V_n13r223.down c_n13w394.down (by decide) (by decide))

private def F_n13r224 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (317, 2)]
private def I_n13r224 : List (ℕ × ℕ) := [(0, 1), (3, 441084719204154), (441084719204156, 441084719204157), (443078019647235, 443078019647236), (443078019647238, 884162738851389), (884162738851391, 884162738851392)]
private def V_n13r224 : PLift (RootOK F_n13r224 I_n13r224 = true) := ⟨by decide +kernel⟩
private def c_n13w395 : PLift ((go 2 F_n13r224 (pp F_n13r224) (ps F_n13r224) 319 0 I_n13r224 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n223 : Ext F_n13r224 319 0 2 :=
  (runD V_n13r224.down c_n13w395.down (by decide) (by decide))

private def c_n13w396 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 319 331 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r225 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (331, 1)]
private def I_n13r225 : List (ℕ × ℕ) := [(0, 1), (3, 1452469562724), (1452469562726, 1452469562727), (1459451527065, 1459451527066), (1459451527068, 2911921089789), (2911921089791, 2911921089792)]
private def V_n13r225 : PLift (RootOK F_n13r225 I_n13r225 = true) := ⟨by decide +kernel⟩
private def c_n13w397 : PLift ((go 2 F_n13r225 (pp F_n13r225) (ps F_n13r225) 333 0 I_n13r225 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n224 : Ext F_n13r225 333 0 2 :=
  (runD V_n13r225.down c_n13w397.down (by decide) (by decide))

private def F_n13r226 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (331, 2)]
private def I_n13r226 : List (ℕ × ℕ) := [(0, 1), (3, 480776196109290), (480776196109292, 480776196109293), (483078455458515, 483078455458516), (483078455458518, 963854651567805), (963854651567807, 963854651567808)]
private def V_n13r226 : PLift (RootOK F_n13r226 I_n13r226 = true) := ⟨by decide +kernel⟩
private def c_n13w398 : PLift ((go 2 F_n13r226 (pp F_n13r226) (ps F_n13r226) 333 0 I_n13r226 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n225 : Ext F_n13r226 333 0 2 :=
  (runD V_n13r226.down c_n13w398.down (by decide) (by decide))

private def c_n13w399 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 333 337 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r227 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (337, 1)]
private def I_n13r227 : List (ℕ × ℕ) := [(0, 1), (3, 1478639327970), (1478639327972, 1478639327973), (1485906841755, 1485906841756), (1485906841758, 2964546169725), (2964546169727, 2964546169728)]
private def V_n13r227 : PLift (RootOK F_n13r227 I_n13r227 = true) := ⟨by decide +kernel⟩
private def c_n13w400 : PLift ((go 2 F_n13r227 (pp F_n13r227) (ps F_n13r227) 339 0 I_n13r227 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n226 : Ext F_n13r227 339 0 2 :=
  (runD V_n13r227.down c_n13w400.down (by decide) (by decide))

private def F_n13r228 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (337, 2)]
private def I_n13r228 : List (ℕ × ℕ) := [(0, 1), (3, 498310224373554), (498310224373556, 498310224373557), (500750605671435, 500750605671436), (500750605671438, 999060830044989), (999060830044991, 999060830044992)]
private def V_n13r228 : PLift (RootOK F_n13r228 I_n13r228 = true) := ⟨by decide +kernel⟩
private def c_n13w401 : PLift ((go 2 F_n13r228 (pp F_n13r228) (ps F_n13r228) 339 0 I_n13r228 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n227 : Ext F_n13r228 339 0 2 :=
  (runD V_n13r228.down c_n13w401.down (by decide) (by decide))

private def c_n13w402 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 339 347 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r229 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (347, 1)]
private def I_n13r229 : List (ℕ × ℕ) := [(0, 1), (3, 1522255603380), (1522255603382, 1522255603383), (1529999032905, 1529999032906), (1529999032908, 3052254636285), (3052254636287, 3052254636288)]
private def V_n13r229 : PLift (RootOK F_n13r229 I_n13r229 = true) := ⟨by decide +kernel⟩
private def c_n13w403 : PLift ((go 2 F_n13r229 (pp F_n13r229) (ps F_n13r229) 349 0 I_n13r229 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n228 : Ext F_n13r229 349 0 2 :=
  (runD V_n13r229.down c_n13w403.down (by decide) (by decide))

private def F_n13r230 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (347, 2)]
private def I_n13r230 : List (ℕ × ℕ) := [(0, 1), (3, 528231465220554), (528231465220556, 528231465220557), (530909664418035, 530909664418036), (530909664418038, 1059141129638589), (1059141129638591, 1059141129638592)]
private def V_n13r230 : PLift (RootOK F_n13r230 I_n13r230 = true) := ⟨by decide +kernel⟩
private def c_n13w404 : PLift ((go 2 F_n13r230 (pp F_n13r230) (ps F_n13r230) 349 0 I_n13r230 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n229 : Ext F_n13r230 349 0 2 :=
  (runD V_n13r230.down c_n13w404.down (by decide) (by decide))

private def F_n13r231 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (349, 1)]
private def I_n13r231 : List (ℕ × ℕ) := [(0, 1), (3, 1530978858462), (1530978858464, 1530978858465), (1538817471135, 1538817471136), (1538817471138, 3069796329597), (3069796329599, 3069796329600)]
private def V_n13r231 : PLift (RootOK F_n13r231 I_n13r231 = true) := ⟨by decide +kernel⟩
private def c_n13w405 : PLift ((go 2 F_n13r231 (pp F_n13r231) (ps F_n13r231) 351 0 I_n13r231 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n230 : Ext F_n13r231 351 0 2 :=
  (runD V_n13r231.down c_n13w405.down (by decide) (by decide))

private def F_n13r232 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (349, 2)]
private def I_n13r232 : List (ℕ × ℕ) := [(0, 1), (3, 534320392450938), (534320392450940, 534320392450941), (537047297426115, 537047297426116), (537047297426118, 1071367689877053), (1071367689877055, 1071367689877056)]
private def V_n13r232 : PLift (RootOK F_n13r232 I_n13r232 = true) := ⟨by decide +kernel⟩
private def c_n13w406 : PLift ((go 2 F_n13r232 (pp F_n13r232) (ps F_n13r232) 351 0 I_n13r232 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n231 : Ext F_n13r232 351 0 2 :=
  (runD V_n13r232.down c_n13w406.down (by decide) (by decide))

private def c_n13w407 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 351 353 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r233 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (353, 1)]
private def I_n13r233 : List (ℕ × ℕ) := [(0, 1), (3, 1548425368626), (1548425368628, 1548425368629), (1556454347595, 1556454347596), (1556454347598, 3104879716221), (3104879716223, 3104879716224)]
private def V_n13r233 : PLift (RootOK F_n13r233 I_n13r233 = true) := ⟨by decide +kernel⟩
private def c_n13w408 : PLift ((go 2 F_n13r233 (pp F_n13r233) (ps F_n13r233) 355 0 I_n13r233 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n232 : Ext F_n13r233 355 0 2 :=
  (runD V_n13r233.down c_n13w408.down (by decide) (by decide))

private def F_n13r234 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (353, 2)]
private def I_n13r234 : List (ℕ × ℕ) := [(0, 1), (3, 546602925972690), (546602925972692, 546602925972693), (549428384701035, 549428384701036), (549428384701038, 1096031310673725), (1096031310673727, 1096031310673728)]
private def V_n13r234 : PLift (RootOK F_n13r234 I_n13r234 = true) := ⟨by decide +kernel⟩
private def c_n13w409 : PLift ((go 2 F_n13r234 (pp F_n13r234) (ps F_n13r234) 355 0 I_n13r234 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n233 : Ext F_n13r234 355 0 2 :=
  (runD V_n13r234.down c_n13w409.down (by decide) (by decide))

private def c_n13w410 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 355 359 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r235 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (359, 1)]
private def I_n13r235 : List (ℕ × ℕ) := [(0, 1), (3, 1574595133872), (1574595133874, 1574595133875), (1582909662285, 1582909662286), (1582909662288, 3157504796157), (3157504796159, 3157504796160)]
private def V_n13r235 : PLift (RootOK F_n13r235 I_n13r235 = true) := ⟨by decide +kernel⟩
private def c_n13w411 : PLift ((go 2 F_n13r235 (pp F_n13r235) (ps F_n13r235) 361 0 I_n13r235 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n234 : Ext F_n13r235 361 0 2 :=
  (runD V_n13r235.down c_n13w411.down (by decide) (by decide))

private def F_n13r236 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (359, 2)]
private def I_n13r236 : List (ℕ × ℕ) := [(0, 1), (3, 565288423907778), (565288423907780, 565288423907781), (568264568760315, 568264568760316), (568264568760318, 1133552992668093), (1133552992668095, 1133552992668096)]
private def V_n13r236 : PLift (RootOK F_n13r236 I_n13r236 = true) := ⟨by decide +kernel⟩
private def c_n13w412 : PLift ((go 2 F_n13r236 (pp F_n13r236) (ps F_n13r236) 361 0 I_n13r236 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n235 : Ext F_n13r236 361 0 2 :=
  (runD V_n13r236.down c_n13w412.down (by decide) (by decide))

private def c_n13w413 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 361 367 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r237 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (367, 1)]
private def I_n13r237 : List (ℕ × ℕ) := [(0, 1), (3, 1609488154200), (1609488154202, 1609488154203), (1618183415205, 1618183415206), (1618183415208, 3227671569405), (3227671569407, 3227671569408)]
private def V_n13r237 : PLift (RootOK F_n13r237 I_n13r237 = true) := ⟨by decide +kernel⟩
private def c_n13w414 : PLift ((go 2 F_n13r237 (pp F_n13r237) (ps F_n13r237) 369 0 I_n13r237 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n236 : Ext F_n13r237 369 0 2 :=
  (runD V_n13r237.down c_n13w414.down (by decide) (by decide))

private def F_n13r238 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (367, 2)]
private def I_n13r238 : List (ℕ × ℕ) := [(0, 1), (3, 590690923439154), (590690923439156, 590690923439157), (593873313380235, 593873313380236), (593873313380238, 1184564236819389), (1184564236819391, 1184564236819392)]
private def V_n13r238 : PLift (RootOK F_n13r238 I_n13r238 = true) := ⟨by decide +kernel⟩
private def c_n13w415 : PLift ((go 2 F_n13r238 (pp F_n13r238) (ps F_n13r238) 369 0 I_n13r238 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n237 : Ext F_n13r238 369 0 2 :=
  (runD V_n13r238.down c_n13w415.down (by decide) (by decide))

private def c_n13w416 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 369 373 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r239 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (373, 1)]
private def I_n13r239 : List (ℕ × ℕ) := [(0, 1), (3, 1635657919446), (1635657919448, 1635657919449), (1644638729895, 1644638729896), (1644638729898, 3280296649341), (3280296649343, 3280296649344)]
private def V_n13r239 : PLift (RootOK F_n13r239 I_n13r239 = true) := ⟨by decide +kernel⟩
private def c_n13w417 : PLift ((go 2 F_n13r239 (pp F_n13r239) (ps F_n13r239) 375 0 I_n13r239 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n238 : Ext F_n13r239 375 0 2 :=
  (runD V_n13r239.down c_n13w417.down (by decide) (by decide))

private def F_n13r240 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (373, 2)]
private def I_n13r240 : List (ℕ × ℕ) := [(0, 1), (3, 610109174801130), (610109174801132, 610109174801133), (613450246250835, 613450246250836), (613450246250838, 1223559421051965), (1223559421051967, 1223559421051968)]
private def V_n13r240 : PLift (RootOK F_n13r240 I_n13r240 = true) := ⟨by decide +kernel⟩
private def c_n13w418 : PLift ((go 2 F_n13r240 (pp F_n13r240) (ps F_n13r240) 375 0 I_n13r240 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n239 : Ext F_n13r240 375 0 2 :=
  (runD V_n13r240.down c_n13w418.down (by decide) (by decide))

private def c_n13w419 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 375 379 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n13r241 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (379, 1)]
private def I_n13r241 : List (ℕ × ℕ) := [(0, 1), (3, 1661827684692), (1661827684694, 1661827684695), (1671094044585, 1671094044586), (1671094044588, 3332921729277), (3332921729279, 3332921729280)]
private def V_n13r241 : PLift (RootOK F_n13r241 I_n13r241 = true) := ⟨by decide +kernel⟩
private def c_n13w420 : PLift ((go 2 F_n13r241 (pp F_n13r241) (ps F_n13r241) 381 0 I_n13r241 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n240 : Ext F_n13r241 381 0 2 :=
  (runD V_n13r241.down c_n13w420.down (by decide) (by decide))

private def F_n13r242 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 3), (379, 2)]
private def I_n13r242 : List (ℕ × ℕ) := [(0, 1), (3, 629841463346058), (629841463346060, 629841463346061), (633344642897715, 633344642897716), (633344642897718, 1263186106243773), (1263186106243775, 1263186106243776)]
private def V_n13r242 : PLift (RootOK F_n13r242 I_n13r242 = true) := ⟨by decide +kernel⟩
private def c_n13w421 : PLift ((go 2 F_n13r242 (pp F_n13r242) (ps F_n13r242) 381 0 I_n13r242 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n241 : Ext F_n13r242 381 0 2 :=
  (runD V_n13r242.down c_n13w421.down (by decide) (by decide))

private def c_n13w422 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 381 389 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w423 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 389 397 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w424 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 397 401 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w425 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 401 409 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w426 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 409 419 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w427 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 419 421 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w428 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 421 431 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w429 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 431 433 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w430 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 433 439 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w431 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 439 443 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w432 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 443 449 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w433 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 449 457 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w434 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 457 463 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w435 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 463 479 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w436 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 479 499 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w437 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 499 541 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w438 : PLift ((go 3 F_n13r198 (pp F_n13r198) (ps F_n13r198) 541 0 I_n13r198 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n242 : Ext F_n13r198 243 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n13r198.down c_n13w360.down (by decide) (by decide)) (ext_split (ext_peel (p := 251) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n198, n13n199]) (by decide)) (runD V_n13r198.down c_n13w363.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 257) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n200, n13n201]) (by decide)) (runD V_n13r198.down c_n13w366.down (by decide) (by decide))) (ext_split (ext_peel (p := 263) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n202, n13n203]) (by decide)) (runD V_n13r198.down c_n13w369.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 269) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n204, n13n205]) (by decide)) (ext_split (ext_peel (p := 271) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n206, n13n207]) (by decide)) (runD V_n13r198.down c_n13w374.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 277) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n208, n13n209]) (by decide)) (runD V_n13r198.down c_n13w377.down (by decide) (by decide))) (ext_split (ext_peel (p := 281) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n210, n13n211]) (by decide)) (ext_peel (p := 283) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n212, n13n213]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n13r198.down c_n13w382.down (by decide) (by decide)) (ext_split (ext_peel (p := 293) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n214, n13n215]) (by decide)) (runD V_n13r198.down c_n13w385.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 307) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n216, n13n217]) (by decide)) (runD V_n13r198.down c_n13w388.down (by decide) (by decide))) (ext_split (ext_peel (p := 311) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n218, n13n219]) (by decide)) (ext_peel (p := 313) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n220, n13n221]) (by decide))))) (ext_split (ext_split (runD V_n13r198.down c_n13w393.down (by decide) (by decide)) (ext_split (ext_peel (p := 317) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n222, n13n223]) (by decide)) (runD V_n13r198.down c_n13w396.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 331) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n224, n13n225]) (by decide)) (runD V_n13r198.down c_n13w399.down (by decide) (by decide))) (ext_split (ext_peel (p := 337) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n226, n13n227]) (by decide)) (runD V_n13r198.down c_n13w402.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 347) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n228, n13n229]) (by decide)) (ext_split (ext_peel (p := 349) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n230, n13n231]) (by decide)) (runD V_n13r198.down c_n13w407.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 353) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n232, n13n233]) (by decide)) (runD V_n13r198.down c_n13w410.down (by decide) (by decide))) (ext_split (ext_peel (p := 359) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n234, n13n235]) (by decide)) (runD V_n13r198.down c_n13w413.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 367) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n236, n13n237]) (by decide)) (ext_split (runD V_n13r198.down c_n13w416.down (by decide) (by decide)) (ext_peel (p := 373) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n238, n13n239]) (by decide)))) (ext_split (ext_split (runD V_n13r198.down c_n13w419.down (by decide) (by decide)) (ext_peel (p := 379) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n13n240, n13n241]) (by decide))) (ext_split (runD V_n13r198.down c_n13w422.down (by decide) (by decide)) (runD V_n13r198.down c_n13w423.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n13r198.down c_n13w424.down (by decide) (by decide)) (ext_split (runD V_n13r198.down c_n13w425.down (by decide) (by decide)) (runD V_n13r198.down c_n13w426.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n13r198.down c_n13w427.down (by decide) (by decide)) (runD V_n13r198.down c_n13w428.down (by decide) (by decide))) (ext_split (runD V_n13r198.down c_n13w429.down (by decide) (by decide)) (runD V_n13r198.down c_n13w430.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n13r198.down c_n13w431.down (by decide) (by decide)) (runD V_n13r198.down c_n13w432.down (by decide) (by decide))) (ext_split (runD V_n13r198.down c_n13w433.down (by decide) (by decide)) (runD V_n13r198.down c_n13w434.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n13r198.down c_n13w435.down (by decide) (by decide)) (runD V_n13r198.down c_n13w436.down (by decide) (by decide))) (ext_split (runD V_n13r198.down c_n13w437.down (by decide) (by decide)) (runD V_n13r198.down c_n13w438.down (by decide) (by decide))))))))

private def F_n13r243 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 4)]
private def I_n13r243 : List (ℕ × ℕ) := [(0, 1), (3, 1051152238002), (1051152238004, 1051152238005), (1062621806715, 1062621806716), (1062621806718, 2113774044717), (2113774044719, 2113774044720)]
private def V_n13r243 : PLift (RootOK F_n13r243 I_n13r243 = true) := ⟨by decide +kernel⟩
private def c_n13w439 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 243 257 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w440 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 257 263 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w441 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 263 269 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w442 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 269 271 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w443 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 271 277 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w444 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 277 281 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w445 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 281 283 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w446 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 283 293 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w447 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 293 307 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w448 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 307 311 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w449 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 311 313 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w450 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 313 317 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w451 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 317 331 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w452 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 331 337 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w453 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 337 347 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w454 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 347 349 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w455 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 349 353 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w456 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 353 359 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w457 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 359 367 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w458 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 367 373 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w459 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 373 383 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w460 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 383 397 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w461 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 397 409 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w462 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 409 421 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w463 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 421 439 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w464 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 439 461 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w465 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 461 491 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n13w466 : PLift ((go 3 F_n13r243 (pp F_n13r243) (ps F_n13r243) 491 0 I_n13r243 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n13n243 : Ext F_n13r243 243 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (runD V_n13r243.down c_n13w439.down (by decide) (by decide)) (ext_split (runD V_n13r243.down c_n13w440.down (by decide) (by decide)) (runD V_n13r243.down c_n13w441.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n13r243.down c_n13w442.down (by decide) (by decide)) (runD V_n13r243.down c_n13w443.down (by decide) (by decide))) (ext_split (runD V_n13r243.down c_n13w444.down (by decide) (by decide)) (runD V_n13r243.down c_n13w445.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n13r243.down c_n13w446.down (by decide) (by decide)) (ext_split (runD V_n13r243.down c_n13w447.down (by decide) (by decide)) (runD V_n13r243.down c_n13w448.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n13r243.down c_n13w449.down (by decide) (by decide)) (runD V_n13r243.down c_n13w450.down (by decide) (by decide))) (ext_split (runD V_n13r243.down c_n13w451.down (by decide) (by decide)) (runD V_n13r243.down c_n13w452.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n13r243.down c_n13w453.down (by decide) (by decide)) (ext_split (runD V_n13r243.down c_n13w454.down (by decide) (by decide)) (runD V_n13r243.down c_n13w455.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n13r243.down c_n13w456.down (by decide) (by decide)) (runD V_n13r243.down c_n13w457.down (by decide) (by decide))) (ext_split (runD V_n13r243.down c_n13w458.down (by decide) (by decide)) (runD V_n13r243.down c_n13w459.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n13r243.down c_n13w460.down (by decide) (by decide)) (ext_split (runD V_n13r243.down c_n13w461.down (by decide) (by decide)) (runD V_n13r243.down c_n13w462.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n13r243.down c_n13w463.down (by decide) (by decide)) (runD V_n13r243.down c_n13w464.down (by decide) (by decide))) (ext_split (runD V_n13r243.down c_n13w465.down (by decide) (by decide)) (runD V_n13r243.down c_n13w466.down (by decide) (by decide)))))))

private lemma k_0 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (179, 3, false)] 181 0 3 (10 ^ 21) :=
  linkI (p := 179) (a := 3) (ex := false) (fun e hae _ => ext_from (E := 5) (by norm_num) (by decide) (fun e h1 h2 => by interval_cases e; exacts [n13n104, n13n105, n13n106]) e hae)

private lemma k_1 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (241, 2, false)] 243 0 3 (10 ^ 21) :=
  linkI (p := 241) (a := 2) (ex := false) (fun e hae _ => ext_from (E := 4) (by norm_num) (by decide) (fun e h1 h2 => by interval_cases e; exacts [n13n197, n13n242, n13n243]) e hae)

end Erdos470S173Ln13

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H3_R1.H2]
  exact ⟨Erdos470S173Ln13.k_0, Erdos470S173Ln13.k_1⟩
