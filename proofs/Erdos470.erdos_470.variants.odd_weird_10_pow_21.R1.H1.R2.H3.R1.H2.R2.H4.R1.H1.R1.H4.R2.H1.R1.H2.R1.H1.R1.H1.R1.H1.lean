import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1: odd weird numbers below 10^21 with prefix 3^2*5*7 and first new prime and exponent as listed in the statement. A kernel-checked exhaustive search over the remaining primes with abundance and size caps, ending at every abundant end in a pseudoperfect witness or a non-deficient proper divisor; the last prime is handled through subset-sum interval lists; the search is cut into small PLift checks joined by window-split and peel lemmas. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of `bdolan02` (PRs 235310, 235023). -/
namespace Erdos470S173Ln00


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

private def F_n00r0 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2)]
private def I_n00r0 : List (ℕ × ℕ) := [(0, 1), (3, 12115530), (12115532, 12115533), (12224835, 12224836), (12224838, 24340365), (24340367, 24340368)]
private def V_n00r0 : PLift (RootOK F_n00r0 I_n00r0 = true) := ⟨by decide +kernel⟩
private def c_n00w0 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 199 223 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r1 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (223, 1)]
private def I_n00r1 : List (ℕ × ℕ) := [(0, 1), (3, 2726104224), (2726104226, 2726104227), (2726138205, 2726138206), (2726138208, 5452242429), (5452242431, 5452242432)]
private def V_n00r1 : PLift (RootOK F_n00r1 I_n00r1 = true) := ⟨by decide +kernel⟩
private def c_n00w1 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 225 162719 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w2 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 162719 164983 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w3 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 164983 167231 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w4 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 167231 169527 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w5 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 169527 171761 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w6 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 171761 173977 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w7 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 173977 176053 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w8 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 176053 178105 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w9 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 178105 180081 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w10 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 180081 182197 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w11 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 182197 184259 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w12 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 184259 186279 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w13 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 186279 188363 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w14 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 188363 190421 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w15 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 190421 192503 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w16 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 192503 194587 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w17 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 194587 196657 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w18 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 196657 198725 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w19 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 198725 200819 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w20 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 200819 202919 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w21 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 202919 205019 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w22 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 205019 207063 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w23 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 207063 209133 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w24 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 209133 211163 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w25 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 211163 213247 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w26 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 213247 215317 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w27 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 215317 217397 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w28 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 217397 219491 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w29 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 219491 221533 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w30 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 221533 223591 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w31 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 223591 225641 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w32 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 225641 227727 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w33 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 227727 229769 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w34 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 229769 231839 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w35 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 231839 233969 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w36 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 233969 236027 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w37 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 236027 238151 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w38 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 238151 240181 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w39 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 240181 242261 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w40 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 242261 244351 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w41 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 244351 246397 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w42 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 246397 248461 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w43 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 248461 250545 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w44 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 250545 252589 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w45 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 252589 254705 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w46 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 254705 256759 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w47 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 256759 258871 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w48 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 258871 260971 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w49 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 260971 263093 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w50 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 263093 265175 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w51 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 265175 267237 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w52 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 267237 269271 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w53 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 269271 271349 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w54 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 271349 273445 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w55 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 273445 275553 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w56 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 275553 277639 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w57 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 277639 279717 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w58 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 279717 281793 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w59 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 281793 283883 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w60 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 283883 285963 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w61 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 285963 288107 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w62 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 288107 290185 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w63 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 290185 292285 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w64 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 292285 294417 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w65 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 294417 296525 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w66 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 296525 298649 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w67 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 298649 300757 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w68 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 300757 302851 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w69 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 302851 304875 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w70 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 304875 306921 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w71 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 306921 309067 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w72 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 309067 311183 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w73 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 311183 313281 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w74 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 313281 315357 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w75 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 315357 317419 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w76 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 317419 319481 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w77 : PLift ((go 2 F_n00r1 (pp F_n00r1) (ps F_n00r1) 319481 0 I_n00r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n0 : Ext F_n00r1 225 0 2 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n00r1.down c_n00w1.down (by decide) (by decide)) (runD V_n00r1.down c_n00w2.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w3.down (by decide) (by decide)) (runD V_n00r1.down c_n00w4.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n00r1.down c_n00w5.down (by decide) (by decide)) (runD V_n00r1.down c_n00w6.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w7.down (by decide) (by decide)) (ext_split (runD V_n00r1.down c_n00w8.down (by decide) (by decide)) (runD V_n00r1.down c_n00w9.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n00r1.down c_n00w10.down (by decide) (by decide)) (runD V_n00r1.down c_n00w11.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w12.down (by decide) (by decide)) (ext_split (runD V_n00r1.down c_n00w13.down (by decide) (by decide)) (runD V_n00r1.down c_n00w14.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n00r1.down c_n00w15.down (by decide) (by decide)) (runD V_n00r1.down c_n00w16.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w17.down (by decide) (by decide)) (ext_split (runD V_n00r1.down c_n00w18.down (by decide) (by decide)) (runD V_n00r1.down c_n00w19.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n00r1.down c_n00w20.down (by decide) (by decide)) (runD V_n00r1.down c_n00w21.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w22.down (by decide) (by decide)) (runD V_n00r1.down c_n00w23.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n00r1.down c_n00w24.down (by decide) (by decide)) (runD V_n00r1.down c_n00w25.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w26.down (by decide) (by decide)) (ext_split (runD V_n00r1.down c_n00w27.down (by decide) (by decide)) (runD V_n00r1.down c_n00w28.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n00r1.down c_n00w29.down (by decide) (by decide)) (runD V_n00r1.down c_n00w30.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w31.down (by decide) (by decide)) (ext_split (runD V_n00r1.down c_n00w32.down (by decide) (by decide)) (runD V_n00r1.down c_n00w33.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n00r1.down c_n00w34.down (by decide) (by decide)) (runD V_n00r1.down c_n00w35.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w36.down (by decide) (by decide)) (ext_split (runD V_n00r1.down c_n00w37.down (by decide) (by decide)) (runD V_n00r1.down c_n00w38.down (by decide) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n00r1.down c_n00w39.down (by decide) (by decide)) (runD V_n00r1.down c_n00w40.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w41.down (by decide) (by decide)) (runD V_n00r1.down c_n00w42.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n00r1.down c_n00w43.down (by decide) (by decide)) (runD V_n00r1.down c_n00w44.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w45.down (by decide) (by decide)) (ext_split (runD V_n00r1.down c_n00w46.down (by decide) (by decide)) (runD V_n00r1.down c_n00w47.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n00r1.down c_n00w48.down (by decide) (by decide)) (runD V_n00r1.down c_n00w49.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w50.down (by decide) (by decide)) (ext_split (runD V_n00r1.down c_n00w51.down (by decide) (by decide)) (runD V_n00r1.down c_n00w52.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n00r1.down c_n00w53.down (by decide) (by decide)) (runD V_n00r1.down c_n00w54.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w55.down (by decide) (by decide)) (ext_split (runD V_n00r1.down c_n00w56.down (by decide) (by decide)) (runD V_n00r1.down c_n00w57.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n00r1.down c_n00w58.down (by decide) (by decide)) (runD V_n00r1.down c_n00w59.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w60.down (by decide) (by decide)) (ext_split (runD V_n00r1.down c_n00w61.down (by decide) (by decide)) (runD V_n00r1.down c_n00w62.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n00r1.down c_n00w63.down (by decide) (by decide)) (runD V_n00r1.down c_n00w64.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w65.down (by decide) (by decide)) (ext_split (runD V_n00r1.down c_n00w66.down (by decide) (by decide)) (runD V_n00r1.down c_n00w67.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n00r1.down c_n00w68.down (by decide) (by decide)) (runD V_n00r1.down c_n00w69.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w70.down (by decide) (by decide)) (ext_split (runD V_n00r1.down c_n00w71.down (by decide) (by decide)) (runD V_n00r1.down c_n00w72.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n00r1.down c_n00w73.down (by decide) (by decide)) (runD V_n00r1.down c_n00w74.down (by decide) (by decide))) (ext_split (runD V_n00r1.down c_n00w75.down (by decide) (by decide)) (ext_split (runD V_n00r1.down c_n00w76.down (by decide) (by decide)) (runD V_n00r1.down c_n00w77.down (by decide) (by decide)))))))))

private def F_n00r2 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (223, 2)]
private def I_n00r2 : List (ℕ × ℕ) := [(0, 1), (3, 1215874402701), (1215874402703, 1215874402704)]
private def V_n00r2 : PLift (RootOK F_n00r2 I_n00r2 = true) := ⟨by decide +kernel⟩
private def c_n00w78 : PLift ((go 2 F_n00r2 (pp F_n00r2) (ps F_n00r2) 225 0 I_n00r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n1 : Ext F_n00r2 225 0 2 :=
  (runD V_n00r2.down c_n00w78.down (by decide) (by decide))

private def F_n00r3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (223, 3)]
private def I_n00r3 : List (ℕ × ℕ) := [(0, 1), (3, 271140016143357), (271140016143359, 271140016143360)]
private def V_n00r3 : PLift (RootOK F_n00r3 I_n00r3 = true) := ⟨by decide +kernel⟩
private def c_n00w79 : PLift ((go 2 F_n00r3 (pp F_n00r3) (ps F_n00r3) 225 0 I_n00r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n2 : Ext F_n00r3 225 0 2 :=
  (runD V_n00r3.down c_n00w79.down (by decide) (by decide))

private def c_n00w80 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 225 227 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (227, 1)]
private def I_n00r4 : List (ℕ × ℕ) := [(0, 1), (3, 2774566356), (2774566358, 2774566359), (2775037545, 2775037546), (2775037548, 5549603901), (5549603903, 5549603904)]
private def V_n00r4 : PLift (RootOK F_n00r4 I_n00r4 = true) := ⟨by decide +kernel⟩
private def c_n00w81 : PLift ((go 2 F_n00r4 (pp F_n00r4) (ps F_n00r4) 229 13665 I_n00r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w82 : PLift ((go 2 F_n00r4 (pp F_n00r4) (ps F_n00r4) 13665 15551 I_n00r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w83 : PLift ((go 2 F_n00r4 (pp F_n00r4) (ps F_n00r4) 15551 17477 I_n00r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w84 : PLift ((go 2 F_n00r4 (pp F_n00r4) (ps F_n00r4) 17477 19417 I_n00r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w85 : PLift ((go 2 F_n00r4 (pp F_n00r4) (ps F_n00r4) 19417 21323 I_n00r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w86 : PLift ((go 2 F_n00r4 (pp F_n00r4) (ps F_n00r4) 21323 23243 I_n00r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w87 : PLift ((go 2 F_n00r4 (pp F_n00r4) (ps F_n00r4) 23243 0 I_n00r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n3 : Ext F_n00r4 229 0 2 :=
  (ext_split (ext_split (runD V_n00r4.down c_n00w81.down (by decide) (by decide)) (ext_split (runD V_n00r4.down c_n00w82.down (by decide) (by decide)) (runD V_n00r4.down c_n00w83.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n00r4.down c_n00w84.down (by decide) (by decide)) (runD V_n00r4.down c_n00w85.down (by decide) (by decide))) (ext_split (runD V_n00r4.down c_n00w86.down (by decide) (by decide)) (runD V_n00r4.down c_n00w87.down (by decide) (by decide)))))

private def F_n00r5 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (227, 2)]
private def I_n00r5 : List (ℕ × ℕ) := [(0, 1), (3, 629850903858), (629850903860, 629850903861), (629933522715, 629933522716), (629933522718, 1259784426573), (1259784426575, 1259784426576)]
private def V_n00r5 : PLift (RootOK F_n00r5 I_n00r5 = true) := ⟨by decide +kernel⟩
private def c_n00w88 : PLift ((go 2 F_n00r5 (pp F_n00r5) (ps F_n00r5) 229 17377 I_n00r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w89 : PLift ((go 2 F_n00r5 (pp F_n00r5) (ps F_n00r5) 17377 19435 I_n00r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w90 : PLift ((go 2 F_n00r5 (pp F_n00r5) (ps F_n00r5) 19435 21383 I_n00r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w91 : PLift ((go 2 F_n00r5 (pp F_n00r5) (ps F_n00r5) 21383 23305 I_n00r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w92 : PLift ((go 2 F_n00r5 (pp F_n00r5) (ps F_n00r5) 23305 25263 I_n00r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w93 : PLift ((go 2 F_n00r5 (pp F_n00r5) (ps F_n00r5) 25263 27211 I_n00r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w94 : PLift ((go 2 F_n00r5 (pp F_n00r5) (ps F_n00r5) 27211 29175 I_n00r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w95 : PLift ((go 2 F_n00r5 (pp F_n00r5) (ps F_n00r5) 29175 0 I_n00r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n4 : Ext F_n00r5 229 0 2 :=
  (ext_split (ext_split (ext_split (runD V_n00r5.down c_n00w88.down (by decide) (by decide)) (runD V_n00r5.down c_n00w89.down (by decide) (by decide))) (ext_split (runD V_n00r5.down c_n00w90.down (by decide) (by decide)) (runD V_n00r5.down c_n00w91.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n00r5.down c_n00w92.down (by decide) (by decide)) (runD V_n00r5.down c_n00w93.down (by decide) (by decide))) (ext_split (runD V_n00r5.down c_n00w94.down (by decide) (by decide)) (runD V_n00r5.down c_n00w95.down (by decide) (by decide)))))

private def F_n00r6 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (227, 3)]
private def I_n00r6 : List (ℕ × ℕ) := [(0, 1), (3, 142976179516812), (142976179516814, 142976179516815), (142994909656305, 142994909656306), (142994909656308, 285971089173117), (285971089173119, 285971089173120)]
private def V_n00r6 : PLift (RootOK F_n00r6 I_n00r6 = true) := ⟨by decide +kernel⟩
private def c_n00w96 : PLift ((go 2 F_n00r6 (pp F_n00r6) (ps F_n00r6) 229 0 I_n00r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n5 : Ext F_n00r6 229 0 2 :=
  (runD V_n00r6.down c_n00w96.down (by decide) (by decide))

private def F_n00r7 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (229, 1)]
private def I_n00r7 : List (ℕ × ℕ) := [(0, 1), (3, 2798797422), (2798797424, 2798797425), (2799487215, 2799487216), (2799487218, 5598284637), (5598284639, 5598284640)]
private def V_n00r7 : PLift (RootOK F_n00r7 I_n00r7 = true) := ⟨by decide +kernel⟩
private def c_n00w97 : PLift ((go 2 F_n00r7 (pp F_n00r7) (ps F_n00r7) 231 10007 I_n00r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w98 : PLift ((go 2 F_n00r7 (pp F_n00r7) (ps F_n00r7) 10007 11901 I_n00r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w99 : PLift ((go 2 F_n00r7 (pp F_n00r7) (ps F_n00r7) 11901 13791 I_n00r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w100 : PLift ((go 2 F_n00r7 (pp F_n00r7) (ps F_n00r7) 13791 15671 I_n00r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w101 : PLift ((go 2 F_n00r7 (pp F_n00r7) (ps F_n00r7) 15671 0 I_n00r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n6 : Ext F_n00r7 231 0 2 :=
  (ext_split (ext_split (runD V_n00r7.down c_n00w97.down (by decide) (by decide)) (runD V_n00r7.down c_n00w98.down (by decide) (by decide))) (ext_split (runD V_n00r7.down c_n00w99.down (by decide) (by decide)) (ext_split (runD V_n00r7.down c_n00w100.down (by decide) (by decide)) (runD V_n00r7.down c_n00w101.down (by decide) (by decide)))))

private def F_n00r8 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (229, 2)]
private def I_n00r8 : List (ℕ × ℕ) := [(0, 1), (3, 640948950690), (640948950692, 640948950693), (641082572235, 641082572236), (641082572238, 1282031522925), (1282031522927, 1282031522928)]
private def V_n00r8 : PLift (RootOK F_n00r8 I_n00r8 = true) := ⟨by decide +kernel⟩
private def c_n00w102 : PLift ((go 2 F_n00r8 (pp F_n00r8) (ps F_n00r8) 231 11549 I_n00r8 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w103 : PLift ((go 2 F_n00r8 (pp F_n00r8) (ps F_n00r8) 11549 13421 I_n00r8 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w104 : PLift ((go 2 F_n00r8 (pp F_n00r8) (ps F_n00r8) 13421 15309 I_n00r8 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w105 : PLift ((go 2 F_n00r8 (pp F_n00r8) (ps F_n00r8) 15309 17251 I_n00r8 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w106 : PLift ((go 2 F_n00r8 (pp F_n00r8) (ps F_n00r8) 17251 0 I_n00r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n7 : Ext F_n00r8 231 0 2 :=
  (ext_split (ext_split (runD V_n00r8.down c_n00w102.down (by decide) (by decide)) (runD V_n00r8.down c_n00w103.down (by decide) (by decide))) (ext_split (runD V_n00r8.down c_n00w104.down (by decide) (by decide)) (ext_split (runD V_n00r8.down c_n00w105.down (by decide) (by decide)) (runD V_n00r8.down c_n00w106.down (by decide) (by decide)))))

private def F_n00r9 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (229, 3)]
private def I_n00r9 : List (ℕ × ℕ) := [(0, 1), (3, 146777334049062), (146777334049064, 146777334049065), (146807909041815, 146807909041816), (146807909041818, 293585243090877), (293585243090879, 293585243090880)]
private def V_n00r9 : PLift (RootOK F_n00r9 I_n00r9 = true) := ⟨by decide +kernel⟩
private def c_n00w107 : PLift ((go 2 F_n00r9 (pp F_n00r9) (ps F_n00r9) 231 0 I_n00r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n8 : Ext F_n00r9 231 0 2 :=
  (runD V_n00r9.down c_n00w107.down (by decide) (by decide))

private def c_n00w108 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 231 233 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r10 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (233, 1)]
private def I_n00r10 : List (ℕ × ℕ) := [(0, 1), (3, 2847259554), (2847259556, 2847259557), (2848386555, 2848386556), (2848386558, 5695646109), (5695646111, 5695646112)]
private def V_n00r10 : PLift (RootOK F_n00r10 I_n00r10 = true) := ⟨by decide +kernel⟩
private def c_n00w109 : PLift ((go 2 F_n00r10 (pp F_n00r10) (ps F_n00r10) 235 6577 I_n00r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w110 : PLift ((go 2 F_n00r10 (pp F_n00r10) (ps F_n00r10) 6577 8331 I_n00r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w111 : PLift ((go 2 F_n00r10 (pp F_n00r10) (ps F_n00r10) 8331 0 I_n00r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n9 : Ext F_n00r10 235 0 2 :=
  (ext_split (runD V_n00r10.down c_n00w109.down (by decide) (by decide)) (ext_split (runD V_n00r10.down c_n00w110.down (by decide) (by decide)) (runD V_n00r10.down c_n00w111.down (by decide) (by decide))))

private def F_n00r11 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (233, 2)]
private def I_n00r11 : List (ℕ × ℕ) := [(0, 1), (3, 663435817146), (663435817148, 663435817149), (663674067315, 663674067316), (663674067318, 1327109884461), (1327109884463, 1327109884464)]
private def V_n00r11 : PLift (RootOK F_n00r11 I_n00r11 = true) := ⟨by decide +kernel⟩
private def c_n00w112 : PLift ((go 2 F_n00r11 (pp F_n00r11) (ps F_n00r11) 235 7459 I_n00r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w113 : PLift ((go 2 F_n00r11 (pp F_n00r11) (ps F_n00r11) 7459 9303 I_n00r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w114 : PLift ((go 2 F_n00r11 (pp F_n00r11) (ps F_n00r11) 9303 0 I_n00r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n10 : Ext F_n00r11 235 0 2 :=
  (ext_split (runD V_n00r11.down c_n00w112.down (by decide) (by decide)) (ext_split (runD V_n00r11.down c_n00w113.down (by decide) (by decide)) (runD V_n00r11.down c_n00w114.down (by decide) (by decide))))

private def F_n00r12 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (233, 3)]
private def I_n00r12 : List (ℕ × ℕ) := [(0, 1), (3, 154580569736082), (154580569736084, 154580569736085), (154636057684395, 154636057684396), (154636057684398, 309216627420477), (309216627420479, 309216627420480)]
private def V_n00r12 : PLift (RootOK F_n00r12 I_n00r12 = true) := ⟨by decide +kernel⟩
private def c_n00w115 : PLift ((go 2 F_n00r12 (pp F_n00r12) (ps F_n00r12) 235 0 I_n00r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n11 : Ext F_n00r12 235 0 2 :=
  (runD V_n00r12.down c_n00w115.down (by decide) (by decide))

private def c_n00w116 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 235 239 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r13 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (239, 1)]
private def I_n00r13 : List (ℕ × ℕ) := [(0, 1), (3, 2919952752), (2919952754, 2919952755), (2921735565, 2921735566), (2921735568, 5841688317), (5841688319, 5841688320)]
private def V_n00r13 : PLift (RootOK F_n00r13 I_n00r13 = true) := ⟨by decide +kernel⟩
private def c_n00w117 : PLift ((go 2 F_n00r13 (pp F_n00r13) (ps F_n00r13) 241 4673 I_n00r13 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w118 : PLift ((go 2 F_n00r13 (pp F_n00r13) (ps F_n00r13) 4673 6067 I_n00r13 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w119 : PLift ((go 2 F_n00r13 (pp F_n00r13) (ps F_n00r13) 6067 0 I_n00r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n12 : Ext F_n00r13 241 0 2 :=
  (ext_split (runD V_n00r13.down c_n00w117.down (by decide) (by decide)) (ext_split (runD V_n00r13.down c_n00w118.down (by decide) (by decide)) (runD V_n00r13.down c_n00w119.down (by decide) (by decide))))

private def F_n00r14 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (239, 2)]
private def I_n00r14 : List (ℕ × ℕ) := [(0, 1), (3, 697893048810), (697893048812, 697893048813), (698294800035, 698294800036), (698294800038, 1396187848845), (1396187848847, 1396187848848)]
private def V_n00r14 : PLift (RootOK F_n00r14 I_n00r14 = true) := ⟨by decide +kernel⟩
private def c_n00w120 : PLift ((go 2 F_n00r14 (pp F_n00r14) (ps F_n00r14) 241 5297 I_n00r14 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w121 : PLift ((go 2 F_n00r14 (pp F_n00r14) (ps F_n00r14) 5297 0 I_n00r14 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n13 : Ext F_n00r14 241 0 2 :=
  (ext_split (runD V_n00r14.down c_n00w120.down (by decide) (by decide)) (runD V_n00r14.down c_n00w121.down (by decide) (by decide)))

private def F_n00r15 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (239, 3)]
private def I_n00r15 : List (ℕ × ℕ) := [(0, 1), (3, 166796463006672), (166796463006674, 166796463006675), (166892457208365, 166892457208366), (166892457208368, 333688920215037), (333688920215039, 333688920215040)]
private def V_n00r15 : PLift (RootOK F_n00r15 I_n00r15 = true) := ⟨by decide +kernel⟩
private def c_n00w122 : PLift ((go 2 F_n00r15 (pp F_n00r15) (ps F_n00r15) 241 0 I_n00r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n14 : Ext F_n00r15 241 0 2 :=
  (runD V_n00r15.down c_n00w122.down (by decide) (by decide))

private def F_n00r16 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (241, 1)]
private def I_n00r16 : List (ℕ × ℕ) := [(0, 1), (3, 2944183818), (2944183820, 2944183821), (2946185235, 2946185236), (2946185238, 5890369053), (5890369055, 5890369056)]
private def V_n00r16 : PLift (RootOK F_n00r16 I_n00r16 = true) := ⟨by decide +kernel⟩
private def c_n00w123 : PLift ((go 2 F_n00r16 (pp F_n00r16) (ps F_n00r16) 243 4339 I_n00r16 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w124 : PLift ((go 2 F_n00r16 (pp F_n00r16) (ps F_n00r16) 4339 5729 I_n00r16 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w125 : PLift ((go 2 F_n00r16 (pp F_n00r16) (ps F_n00r16) 5729 0 I_n00r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n15 : Ext F_n00r16 243 0 2 :=
  (ext_split (runD V_n00r16.down c_n00w123.down (by decide) (by decide)) (ext_split (runD V_n00r16.down c_n00w124.down (by decide) (by decide)) (runD V_n00r16.down c_n00w125.down (by decide) (by decide))))

private def F_n00r17 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (241, 2)]
private def I_n00r17 : List (ℕ × ℕ) := [(0, 1), (3, 709572641226), (709572641228, 709572641229), (710030641635, 710030641636), (710030641638, 1419603282861), (1419603282863, 1419603282864)]
private def V_n00r17 : PLift (RootOK F_n00r17 I_n00r17 = true) := ⟨by decide +kernel⟩
private def c_n00w126 : PLift ((go 2 F_n00r17 (pp F_n00r17) (ps F_n00r17) 243 4917 I_n00r17 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w127 : PLift ((go 2 F_n00r17 (pp F_n00r17) (ps F_n00r17) 4917 0 I_n00r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n16 : Ext F_n00r17 243 0 2 :=
  (ext_split (runD V_n00r17.down c_n00w126.down (by decide) (by decide)) (runD V_n00r17.down c_n00w127.down (by decide) (by decide)))

private def F_n00r18 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (241, 3)]
private def I_n00r18 : List (ℕ × ℕ) := [(0, 1), (3, 171007030876554), (171007030876556, 171007030876557), (171117384634035, 171117384634036), (171117384634038, 342124415510589), (342124415510591, 342124415510592)]
private def V_n00r18 : PLift (RootOK F_n00r18 I_n00r18 = true) := ⟨by decide +kernel⟩
private def c_n00w128 : PLift ((go 2 F_n00r18 (pp F_n00r18) (ps F_n00r18) 243 0 I_n00r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n17 : Ext F_n00r18 243 0 2 :=
  (runD V_n00r18.down c_n00w128.down (by decide) (by decide))

private def c_n00w129 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 243 251 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r19 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (251, 1)]
private def I_n00r19 : List (ℕ × ℕ) := [(0, 1), (3, 3065339148), (3065339150, 3065339151), (3068433585, 3068433586), (3068433588, 6133772733), (6133772735, 6133772736)]
private def V_n00r19 : PLift (RootOK F_n00r19 I_n00r19 = true) := ⟨by decide +kernel⟩
private def c_n00w130 : PLift ((go 2 F_n00r19 (pp F_n00r19) (ps F_n00r19) 253 3313 I_n00r19 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w131 : PLift ((go 2 F_n00r19 (pp F_n00r19) (ps F_n00r19) 3313 0 I_n00r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n18 : Ext F_n00r19 253 0 2 :=
  (ext_split (runD V_n00r19.down c_n00w130.down (by decide) (by decide)) (runD V_n00r19.down c_n00w131.down (by decide) (by decide)))

private def F_n00r20 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (251, 2)]
private def I_n00r20 : List (ℕ × ℕ) := [(0, 1), (3, 769424467266), (769424467268, 769424467269), (770176829835, 770176829836), (770176829838, 1539601297101), (1539601297103, 1539601297104)]
private def V_n00r20 : PLift (RootOK F_n00r20 I_n00r20 = true) := ⟨by decide +kernel⟩
private def c_n00w132 : PLift ((go 2 F_n00r20 (pp F_n00r20) (ps F_n00r20) 253 3847 I_n00r20 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w133 : PLift ((go 2 F_n00r20 (pp F_n00r20) (ps F_n00r20) 3847 0 I_n00r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n19 : Ext F_n00r20 253 0 2 :=
  (ext_split (runD V_n00r20.down c_n00w132.down (by decide) (by decide)) (runD V_n00r20.down c_n00w133.down (by decide) (by decide)))

private def F_n00r21 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (251, 3)]
private def I_n00r21 : List (ℕ × ℕ) := [(0, 1), (3, 193125565624884), (193125565624886, 193125565624887), (193314384288585, 193314384288586), (193314384288588, 386439949913469), (386439949913471, 386439949913472)]
private def V_n00r21 : PLift (RootOK F_n00r21 I_n00r21 = true) := ⟨by decide +kernel⟩
private def c_n00w134 : PLift ((go 2 F_n00r21 (pp F_n00r21) (ps F_n00r21) 253 0 I_n00r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n20 : Ext F_n00r21 253 0 2 :=
  (runD V_n00r21.down c_n00w134.down (by decide) (by decide))

private def c_n00w135 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 253 257 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r22 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (257, 1)]
private def I_n00r22 : List (ℕ × ℕ) := [(0, 1), (3, 3138032346), (3138032348, 3138032349), (3141782595, 3141782596), (3141782598, 6279814941), (6279814943, 6279814944)]
private def V_n00r22 : PLift (RootOK F_n00r22 I_n00r22 = true) := ⟨by decide +kernel⟩
private def c_n00w136 : PLift ((go 2 F_n00r22 (pp F_n00r22) (ps F_n00r22) 259 3011 I_n00r22 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w137 : PLift ((go 2 F_n00r22 (pp F_n00r22) (ps F_n00r22) 3011 0 I_n00r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n21 : Ext F_n00r22 259 0 2 :=
  (ext_split (runD V_n00r22.down c_n00w136.down (by decide) (by decide)) (runD V_n00r22.down c_n00w137.down (by decide) (by decide)))

private def F_n00r23 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (257, 2)]
private def I_n00r23 : List (ℕ × ℕ) := [(0, 1), (3, 806498654058), (806498654060, 806498654061), (807438126915, 807438126916), (807438126918, 1613936780973), (1613936780975, 1613936780976)]
private def V_n00r23 : PLift (RootOK F_n00r23 I_n00r23 = true) := ⟨by decide +kernel⟩
private def c_n00w138 : PLift ((go 2 F_n00r23 (pp F_n00r23) (ps F_n00r23) 259 0 I_n00r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n22 : Ext F_n00r23 259 0 2 :=
  (runD V_n00r23.down c_n00w138.down (by decide) (by decide))

private def F_n00r24 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (257, 3)]
private def I_n00r24 : List (ℕ × ℕ) := [(0, 1), (3, 207270178434042), (207270178434044, 207270178434045), (207511598617155, 207511598617156), (207511598617158, 414781777051197), (414781777051199, 414781777051200)]
private def V_n00r24 : PLift (RootOK F_n00r24 I_n00r24 = true) := ⟨by decide +kernel⟩
private def c_n00w139 : PLift ((go 2 F_n00r24 (pp F_n00r24) (ps F_n00r24) 259 0 I_n00r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n23 : Ext F_n00r24 259 0 2 :=
  (runD V_n00r24.down c_n00w139.down (by decide) (by decide))

private def c_n00w140 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 259 263 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r25 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (263, 1)]
private def I_n00r25 : List (ℕ × ℕ) := [(0, 1), (3, 3210725544), (3210725546, 3210725547), (3215131605, 3215131606), (3215131608, 6425857149), (6425857151, 6425857152)]
private def V_n00r25 : PLift (RootOK F_n00r25 I_n00r25 = true) := ⟨by decide +kernel⟩
private def c_n00w141 : PLift ((go 2 F_n00r25 (pp F_n00r25) (ps F_n00r25) 265 2767 I_n00r25 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w142 : PLift ((go 2 F_n00r25 (pp F_n00r25) (ps F_n00r25) 2767 0 I_n00r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n24 : Ext F_n00r25 265 0 2 :=
  (ext_split (runD V_n00r25.down c_n00w141.down (by decide) (by decide)) (runD V_n00r25.down c_n00w142.down (by decide) (by decide)))

private def F_n00r26 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (263, 2)]
private def I_n00r26 : List (ℕ × ℕ) := [(0, 1), (3, 844445159226), (844445159228, 844445159229), (845579612115, 845579612116), (845579612118, 1690024771341), (1690024771343, 1690024771344)]
private def V_n00r26 : PLift (RootOK F_n00r26 I_n00r26 = true) := ⟨by decide +kernel⟩
private def c_n00w143 : PLift ((go 2 F_n00r26 (pp F_n00r26) (ps F_n00r26) 265 0 I_n00r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n25 : Ext F_n00r26 265 0 2 :=
  (runD V_n00r26.down c_n00w143.down (by decide) (by decide))

private def F_n00r27 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (263, 3)]
private def I_n00r27 : List (ℕ × ℕ) := [(0, 1), (3, 222089101217592), (222089101217594, 222089101217595), (222387437986245, 222387437986246), (222387437986248, 444476539203837), (444476539203839, 444476539203840)]
private def V_n00r27 : PLift (RootOK F_n00r27 I_n00r27 = true) := ⟨by decide +kernel⟩
private def c_n00w144 : PLift ((go 2 F_n00r27 (pp F_n00r27) (ps F_n00r27) 265 0 I_n00r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n26 : Ext F_n00r27 265 0 2 :=
  (runD V_n00r27.down c_n00w144.down (by decide) (by decide))

private def c_n00w145 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 265 269 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r28 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (269, 1)]
private def I_n00r28 : List (ℕ × ℕ) := [(0, 1), (3, 3283418742), (3283418744, 3283418745), (3288480615, 3288480616), (3288480618, 6571899357), (6571899359, 6571899360)]
private def V_n00r28 : PLift (RootOK F_n00r28 I_n00r28 = true) := ⟨by decide +kernel⟩
private def c_n00w146 : PLift ((go 2 F_n00r28 (pp F_n00r28) (ps F_n00r28) 271 0 I_n00r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n27 : Ext F_n00r28 271 0 2 :=
  (runD V_n00r28.down c_n00w146.down (by decide) (by decide))

private def F_n00r29 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (269, 2)]
private def I_n00r29 : List (ℕ × ℕ) := [(0, 1), (3, 883263982770), (883263982772, 883263982773), (884601285435, 884601285436), (884601285438, 1767865268205), (1767865268207, 1767865268208)]
private def V_n00r29 : PLift (RootOK F_n00r29 I_n00r29 = true) := ⟨by decide +kernel⟩
private def c_n00w147 : PLift ((go 2 F_n00r29 (pp F_n00r29) (ps F_n00r29) 271 0 I_n00r29 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n28 : Ext F_n00r29 271 0 2 :=
  (runD V_n00r29.down c_n00w147.down (by decide) (by decide))

private def F_n00r30 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (269, 3)]
private def I_n00r30 : List (ℕ × ℕ) := [(0, 1), (3, 237598035706302), (237598035706304, 237598035706305), (237957745782015, 237957745782016), (237957745782018, 475555781488317), (475555781488319, 475555781488320)]
private def V_n00r30 : PLift (RootOK F_n00r30 I_n00r30 = true) := ⟨by decide +kernel⟩
private def c_n00w148 : PLift ((go 2 F_n00r30 (pp F_n00r30) (ps F_n00r30) 271 0 I_n00r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n29 : Ext F_n00r30 271 0 2 :=
  (runD V_n00r30.down c_n00w148.down (by decide) (by decide))

private def F_n00r31 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (271, 1)]
private def I_n00r31 : List (ℕ × ℕ) := [(0, 1), (3, 3307649808), (3307649810, 3307649811), (3312930285, 3312930286), (3312930288, 6620580093), (6620580095, 6620580096)]
private def V_n00r31 : PLift (RootOK F_n00r31 I_n00r31 = true) := ⟨by decide +kernel⟩
private def c_n00w149 : PLift ((go 2 F_n00r31 (pp F_n00r31) (ps F_n00r31) 273 0 I_n00r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n30 : Ext F_n00r31 273 0 2 :=
  (runD V_n00r31.down c_n00w149.down (by decide) (by decide))

private def F_n00r32 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (271, 2)]
private def I_n00r32 : List (ℕ × ℕ) := [(0, 1), (3, 896397439146), (896397439148, 896397439149), (897804107235, 897804107236), (897804107238, 1794201546381), (1794201546383, 1794201546384)]
private def V_n00r32 : PLift (RootOK F_n00r32 I_n00r32 = true) := ⟨by decide +kernel⟩
private def c_n00w150 : PLift ((go 2 F_n00r32 (pp F_n00r32) (ps F_n00r32) 273 0 I_n00r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n31 : Ext F_n00r32 273 0 2 :=
  (runD V_n00r32.down c_n00w150.down (by decide) (by decide))

private def F_n00r33 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (271, 3)]
private def I_n00r33 : List (ℕ × ℕ) := [(0, 1), (3, 242923730349744), (242923730349746, 242923730349747), (243304913060685, 243304913060686), (243304913060688, 486228643410429), (486228643410431, 486228643410432)]
private def V_n00r33 : PLift (RootOK F_n00r33 I_n00r33 = true) := ⟨by decide +kernel⟩
private def c_n00w151 : PLift ((go 2 F_n00r33 (pp F_n00r33) (ps F_n00r33) 273 0 I_n00r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n32 : Ext F_n00r33 273 0 2 :=
  (runD V_n00r33.down c_n00w151.down (by decide) (by decide))

private def c_n00w152 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 273 277 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r34 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (277, 1)]
private def I_n00r34 : List (ℕ × ℕ) := [(0, 1), (3, 3380343006), (3380343008, 3380343009), (3386279295, 3386279296), (3386279298, 6766622301), (6766622303, 6766622304)]
private def V_n00r34 : PLift (RootOK F_n00r34 I_n00r34 = true) := ⟨by decide +kernel⟩
private def c_n00w153 : PLift ((go 2 F_n00r34 (pp F_n00r34) (ps F_n00r34) 279 0 I_n00r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n33 : Ext F_n00r34 279 0 2 :=
  (runD V_n00r34.down c_n00w153.down (by decide) (by decide))

private def F_n00r35 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (277, 2)]
private def I_n00r35 : List (ℕ × ℕ) := [(0, 1), (3, 936379353858), (936379353860, 936379353861), (937999364715, 937999364716), (937999364718, 1874378718573), (1874378718575, 1874378718576)]
private def V_n00r35 : PLift (RootOK F_n00r35 I_n00r35 = true) := ⟨by decide +kernel⟩
private def c_n00w154 : PLift ((go 2 F_n00r35 (pp F_n00r35) (ps F_n00r35) 279 0 I_n00r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n34 : Ext F_n00r35 279 0 2 :=
  (runD V_n00r35.down c_n00w154.down (by decide) (by decide))

private def F_n00r36 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (277, 3)]
private def I_n00r36 : List (ℕ × ℕ) := [(0, 1), (3, 259377105359862), (259377105359864, 259377105359865), (259825824026055, 259825824026056), (259825824026058, 519202929385917), (519202929385919, 519202929385920)]
private def V_n00r36 : PLift (RootOK F_n00r36 I_n00r36 = true) := ⟨by decide +kernel⟩
private def c_n00w155 : PLift ((go 2 F_n00r36 (pp F_n00r36) (ps F_n00r36) 279 0 I_n00r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n35 : Ext F_n00r36 279 0 2 :=
  (runD V_n00r36.down c_n00w155.down (by decide) (by decide))

private def c_n00w156 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 279 281 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r37 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (281, 1)]
private def I_n00r37 : List (ℕ × ℕ) := [(0, 1), (3, 3428805138), (3428805140, 3428805141), (3435178635, 3435178636), (3435178638, 6863983773), (6863983775, 6863983776)]
private def V_n00r37 : PLift (RootOK F_n00r37 I_n00r37 = true) := ⟨by decide +kernel⟩
private def c_n00w157 : PLift ((go 2 F_n00r37 (pp F_n00r37) (ps F_n00r37) 283 0 I_n00r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n36 : Ext F_n00r37 283 0 2 :=
  (runD V_n00r37.down c_n00w157.down (by decide) (by decide))

private def F_n00r38 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (281, 2)]
private def I_n00r38 : List (ℕ × ℕ) := [(0, 1), (3, 963518584986), (963518584988, 963518584989), (965285196435, 965285196436), (965285196438, 1928803781421), (1928803781423, 1928803781424)]
private def V_n00r38 : PLift (RootOK F_n00r38 I_n00r38 = true) := ⟨by decide +kernel⟩
private def c_n00w158 : PLift ((go 2 F_n00r38 (pp F_n00r38) (ps F_n00r38) 283 0 I_n00r38 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n37 : Ext F_n00r38 283 0 2 :=
  (runD V_n00r38.down c_n00w158.down (by decide) (by decide))

private def F_n00r39 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (281, 3)]
private def I_n00r39 : List (ℕ × ℕ) := [(0, 1), (3, 270748746722274), (270748746722276, 270748746722277), (271245140198235, 271245140198236), (271245140198238, 541993886920509), (541993886920511, 541993886920512)]
private def V_n00r39 : PLift (RootOK F_n00r39 I_n00r39 = true) := ⟨by decide +kernel⟩
private def c_n00w159 : PLift ((go 2 F_n00r39 (pp F_n00r39) (ps F_n00r39) 283 0 I_n00r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n38 : Ext F_n00r39 283 0 2 :=
  (runD V_n00r39.down c_n00w159.down (by decide) (by decide))

private def F_n00r40 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (283, 1)]
private def I_n00r40 : List (ℕ × ℕ) := [(0, 1), (3, 3453036204), (3453036206, 3453036207), (3459628305, 3459628306), (3459628308, 6912664509), (6912664511, 6912664512)]
private def V_n00r40 : PLift (RootOK F_n00r40 I_n00r40 = true) := ⟨by decide +kernel⟩
private def c_n00w160 : PLift ((go 2 F_n00r40 (pp F_n00r40) (ps F_n00r40) 285 0 I_n00r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n39 : Ext F_n00r40 285 0 2 :=
  (runD V_n00r40.down c_n00w160.down (by decide) (by decide))

private def F_n00r41 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (283, 2)]
private def I_n00r41 : List (ℕ × ℕ) := [(0, 1), (3, 977233586946), (977233586948, 977233586949), (979074810315, 979074810316), (979074810318, 1956308397261), (1956308397263, 1956308397264)]
private def V_n00r41 : PLift (RootOK F_n00r41 I_n00r41 = true) := ⟨by decide +kernel⟩
private def c_n00w161 : PLift ((go 2 F_n00r41 (pp F_n00r41) (ps F_n00r41) 285 0 I_n00r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n40 : Ext F_n00r41 285 0 2 :=
  (runD V_n00r41.down c_n00w161.down (by decide) (by decide))

private def F_n00r42 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (283, 3)]
private def I_n00r42 : List (ℕ × ℕ) := [(0, 1), (3, 276557129446932), (276557129446934, 276557129446935), (277078171319145, 277078171319146), (277078171319148, 553635300766077), (553635300766079, 553635300766080)]
private def V_n00r42 : PLift (RootOK F_n00r42 I_n00r42 = true) := ⟨by decide +kernel⟩
private def c_n00w162 : PLift ((go 2 F_n00r42 (pp F_n00r42) (ps F_n00r42) 285 0 I_n00r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n41 : Ext F_n00r42 285 0 2 :=
  (runD V_n00r42.down c_n00w162.down (by decide) (by decide))

private def c_n00w163 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 285 293 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r43 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (293, 1)]
private def I_n00r43 : List (ℕ × ℕ) := [(0, 1), (3, 3574191534), (3574191536, 3574191537), (3581876655, 3581876656), (3581876658, 7156068189), (7156068191, 7156068192)]
private def V_n00r43 : PLift (RootOK F_n00r43 I_n00r43 = true) := ⟨by decide +kernel⟩
private def c_n00w164 : PLift ((go 2 F_n00r43 (pp F_n00r43) (ps F_n00r43) 295 0 I_n00r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n42 : Ext F_n00r43 295 0 2 :=
  (runD V_n00r43.down c_n00w164.down (by decide) (by decide))

private def F_n00r44 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (293, 2)]
private def I_n00r44 : List (ℕ × ℕ) := [(0, 1), (3, 1047262460706), (1047262460708, 1047262460709), (1049489859915, 1049489859916), (1049489859918, 2096752320621), (2096752320623, 2096752320624)]
private def V_n00r44 : PLift (RootOK F_n00r44 I_n00r44 = true) := ⟨by decide +kernel⟩
private def c_n00w165 : PLift ((go 2 F_n00r44 (pp F_n00r44) (ps F_n00r44) 295 0 I_n00r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n43 : Ext F_n00r44 295 0 2 :=
  (runD V_n00r44.down c_n00w165.down (by decide) (by decide))

private def F_n00r45 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (293, 3)]
private def I_n00r45 : List (ℕ × ℕ) := [(0, 1), (3, 306847925328102), (306847925328104, 306847925328105), (307500528955095, 307500528955096), (307500528955098, 614348454283197), (614348454283199, 614348454283200)]
private def V_n00r45 : PLift (RootOK F_n00r45 I_n00r45 = true) := ⟨by decide +kernel⟩
private def c_n00w166 : PLift ((go 2 F_n00r45 (pp F_n00r45) (ps F_n00r45) 295 0 I_n00r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n44 : Ext F_n00r45 295 0 2 :=
  (runD V_n00r45.down c_n00w166.down (by decide) (by decide))

private def c_n00w167 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 295 307 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r46 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (307, 1)]
private def I_n00r46 : List (ℕ × ℕ) := [(0, 1), (3, 3743808996), (3743808998, 3743808999), (3753024345, 3753024346), (3753024348, 7496833341), (7496833343, 7496833344)]
private def V_n00r46 : PLift (RootOK F_n00r46 I_n00r46 = true) := ⟨by decide +kernel⟩
private def c_n00w168 : PLift ((go 2 F_n00r46 (pp F_n00r46) (ps F_n00r46) 309 0 I_n00r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n45 : Ext F_n00r46 309 0 2 :=
  (runD V_n00r46.down c_n00w168.down (by decide) (by decide))

private def F_n00r47 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (307, 2)]
private def I_n00r47 : List (ℕ × ℕ) := [(0, 1), (3, 1149373703058), (1149373703060, 1149373703061), (1152178473915, 1152178473916), (1152178473918, 2301552176973), (2301552176975, 2301552176976)]
private def V_n00r47 : PLift (RootOK F_n00r47 I_n00r47 = true) := ⟨by decide +kernel⟩
private def c_n00w169 : PLift ((go 2 F_n00r47 (pp F_n00r47) (ps F_n00r47) 309 0 I_n00r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n46 : Ext F_n00r47 309 0 2 :=
  (runD V_n00r47.down c_n00w169.down (by decide) (by decide))

private def F_n00r48 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (307, 3)]
private def I_n00r48 : List (ℕ × ℕ) := [(0, 1), (3, 352857751180092), (352857751180094, 352857751180095), (353718791491905, 353718791491906), (353718791491908, 706576542671997), (706576542671999, 706576542672000)]
private def V_n00r48 : PLift (RootOK F_n00r48 I_n00r48 = true) := ⟨by decide +kernel⟩
private def c_n00w170 : PLift ((go 2 F_n00r48 (pp F_n00r48) (ps F_n00r48) 309 0 I_n00r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n47 : Ext F_n00r48 309 0 2 :=
  (runD V_n00r48.down c_n00w170.down (by decide) (by decide))

private def c_n00w171 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 309 311 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r49 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (311, 1)]
private def I_n00r49 : List (ℕ × ℕ) := [(0, 1), (3, 3792271128), (3792271130, 3792271131), (3801923685, 3801923686), (3801923688, 7594194813), (7594194815, 7594194816)]
private def V_n00r49 : PLift (RootOK F_n00r49 I_n00r49 = true) := ⟨by decide +kernel⟩
private def c_n00w172 : PLift ((go 2 F_n00r49 (pp F_n00r49) (ps F_n00r49) 313 0 I_n00r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n48 : Ext F_n00r49 313 0 2 :=
  (runD V_n00r49.down c_n00w172.down (by decide) (by decide))

private def F_n00r50 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (311, 2)]
private def I_n00r50 : List (ℕ × ℕ) := [(0, 1), (3, 1179420662106), (1179420662108, 1179420662109), (1182398266035, 1182398266036), (1182398266038, 2361818928141), (2361818928143, 2361818928144)]
private def V_n00r50 : PLift (RootOK F_n00r50 I_n00r50 = true) := ⟨by decide +kernel⟩
private def c_n00w173 : PLift ((go 2 F_n00r50 (pp F_n00r50) (ps F_n00r50) 313 0 I_n00r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n49 : Ext F_n00r50 313 0 2 :=
  (runD V_n00r50.down c_n00w173.down (by decide) (by decide))

private def F_n00r51 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (311, 3)]
private def I_n00r51 : List (ℕ × ℕ) := [(0, 1), (3, 366799850256264), (366799850256266, 366799850256267), (367725860736885, 367725860736886), (367725860736888, 734525710993149), (734525710993151, 734525710993152)]
private def V_n00r51 : PLift (RootOK F_n00r51 I_n00r51 = true) := ⟨by decide +kernel⟩
private def c_n00w174 : PLift ((go 2 F_n00r51 (pp F_n00r51) (ps F_n00r51) 313 0 I_n00r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n50 : Ext F_n00r51 313 0 2 :=
  (runD V_n00r51.down c_n00w174.down (by decide) (by decide))

private def F_n00r52 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (313, 1)]
private def I_n00r52 : List (ℕ × ℕ) := [(0, 1), (3, 3816502194), (3816502196, 3816502197), (3826373355, 3826373356), (3826373358, 7642875549), (7642875551, 7642875552)]
private def V_n00r52 : PLift (RootOK F_n00r52 I_n00r52 = true) := ⟨by decide +kernel⟩
private def c_n00w175 : PLift ((go 2 F_n00r52 (pp F_n00r52) (ps F_n00r52) 315 0 I_n00r52 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n51 : Ext F_n00r52 315 0 2 :=
  (runD V_n00r52.down c_n00w175.down (by decide) (by decide))

private def F_n00r53 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (313, 2)]
private def I_n00r53 : List (ℕ × ℕ) := [(0, 1), (3, 1194589528026), (1194589528028, 1194589528029), (1197654860115, 1197654860116), (1197654860118, 2392244388141), (2392244388143, 2392244388144)]
private def V_n00r53 : PLift (RootOK F_n00r53 I_n00r53 = true) := ⟨by decide +kernel⟩
private def c_n00w176 : PLift ((go 2 F_n00r53 (pp F_n00r53) (ps F_n00r53) 315 0 I_n00r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n52 : Ext F_n00r53 315 0 2 :=
  (runD V_n00r53.down c_n00w176.down (by decide) (by decide))

private def F_n00r54 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (313, 3)]
private def I_n00r54 : List (ℕ × ℕ) := [(0, 1), (3, 373906546613442), (373906546613444, 373906546613445), (374865971215995, 374865971215996), (374865971215998, 748772517829437), (748772517829439, 748772517829440)]
private def V_n00r54 : PLift (RootOK F_n00r54 I_n00r54 = true) := ⟨by decide +kernel⟩
private def c_n00w177 : PLift ((go 2 F_n00r54 (pp F_n00r54) (ps F_n00r54) 315 0 I_n00r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n53 : Ext F_n00r54 315 0 2 :=
  (runD V_n00r54.down c_n00w177.down (by decide) (by decide))

private def c_n00w178 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 315 317 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r55 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (317, 1)]
private def I_n00r55 : List (ℕ × ℕ) := [(0, 1), (3, 3864964326), (3864964328, 3864964329), (3875272695, 3875272696), (3875272698, 7740237021), (7740237023, 7740237024)]
private def V_n00r55 : PLift (RootOK F_n00r55 I_n00r55 = true) := ⟨by decide +kernel⟩
private def c_n00w179 : PLift ((go 2 F_n00r55 (pp F_n00r55) (ps F_n00r55) 319 0 I_n00r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n54 : Ext F_n00r55 319 0 2 :=
  (runD V_n00r55.down c_n00w179.down (by decide) (by decide))

private def F_n00r56 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (317, 2)]
private def I_n00r56 : List (ℕ × ℕ) := [(0, 1), (3, 1225218032658), (1225218032660, 1225218032661), (1228461444315, 1228461444316), (1228461444318, 2453679476973), (2453679476975, 2453679476976)]
private def V_n00r56 : PLift (RootOK F_n00r56 I_n00r56 = true) := ⟨by decide +kernel⟩
private def c_n00w180 : PLift ((go 2 F_n00r56 (pp F_n00r56) (ps F_n00r56) 319 0 I_n00r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n55 : Ext F_n00r56 319 0 2 :=
  (runD V_n00r56.down c_n00w180.down (by decide) (by decide))

private def F_n00r57 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (317, 3)]
private def I_n00r57 : List (ℕ × ℕ) := [(0, 1), (3, 388394140693902), (388394140693904, 388394140693905), (389422277847855, 389422277847856), (389422277847858, 777816418541757), (777816418541759, 777816418541760)]
private def V_n00r57 : PLift (RootOK F_n00r57 I_n00r57 = true) := ⟨by decide +kernel⟩
private def c_n00w181 : PLift ((go 2 F_n00r57 (pp F_n00r57) (ps F_n00r57) 319 0 I_n00r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n56 : Ext F_n00r57 319 0 2 :=
  (runD V_n00r57.down c_n00w181.down (by decide) (by decide))

private def c_n00w182 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 319 331 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r58 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (331, 1)]
private def I_n00r58 : List (ℕ × ℕ) := [(0, 1), (3, 4034581788), (4034581790, 4034581791), (4046420385, 4046420386), (4046420388, 8081002173), (8081002175, 8081002176)]
private def V_n00r58 : PLift (RootOK F_n00r58 I_n00r58 = true) := ⟨by decide +kernel⟩
private def c_n00w183 : PLift ((go 2 F_n00r58 (pp F_n00r58) (ps F_n00r58) 333 0 I_n00r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n57 : Ext F_n00r58 333 0 2 :=
  (runD V_n00r58.down c_n00w183.down (by decide) (by decide))

private def F_n00r59 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (331, 2)]
private def I_n00r59 : List (ℕ × ℕ) := [(0, 1), (3, 1335470913186), (1335470913188, 1335470913189), (1339365147435, 1339365147436), (1339365147438, 2674836060621), (2674836060623, 2674836060624)]
private def V_n00r59 : PLift (RootOK F_n00r59 I_n00r59 = true) := ⟨by decide +kernel⟩
private def c_n00w184 : PLift ((go 2 F_n00r59 (pp F_n00r59) (ps F_n00r59) 333 0 I_n00r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n58 : Ext F_n00r59 333 0 2 :=
  (runD V_n00r59.down c_n00w184.down (by decide) (by decide))

private def F_n00r60 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (331, 3)]
private def I_n00r60 : List (ℕ × ℕ) := [(0, 1), (3, 442040896605924), (442040896605926, 442040896605927), (443329863800985, 443329863800986), (443329863800988, 885370760406909), (885370760406911, 885370760406912)]
private def V_n00r60 : PLift (RootOK F_n00r60 I_n00r60 = true) := ⟨by decide +kernel⟩
private def c_n00w185 : PLift ((go 2 F_n00r60 (pp F_n00r60) (ps F_n00r60) 333 0 I_n00r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n59 : Ext F_n00r60 333 0 2 :=
  (runD V_n00r60.down c_n00w185.down (by decide) (by decide))

private def c_n00w186 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 333 337 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r61 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (337, 1)]
private def I_n00r61 : List (ℕ × ℕ) := [(0, 1), (3, 4107274986), (4107274988, 4107274989), (4119769395, 4119769396), (4119769398, 8227044381), (8227044383, 8227044384)]
private def V_n00r61 : PLift (RootOK F_n00r61 I_n00r61 = true) := ⟨by decide +kernel⟩
private def c_n00w187 : PLift ((go 2 F_n00r61 (pp F_n00r61) (ps F_n00r61) 339 0 I_n00r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n60 : Ext F_n00r61 339 0 2 :=
  (runD V_n00r61.down c_n00w187.down (by decide) (by decide))

private def F_n00r62 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (337, 2)]
private def I_n00r62 : List (ℕ × ℕ) := [(0, 1), (3, 1384176011658), (1384176011660, 1384176011661), (1388362286115, 1388362286116), (1388362286118, 2772538297773), (2772538297775, 2772538297776)]
private def V_n00r62 : PLift (RootOK F_n00r62 I_n00r62 = true) := ⟨by decide +kernel⟩
private def c_n00w188 : PLift ((go 2 F_n00r62 (pp F_n00r62) (ps F_n00r62) 339 0 I_n00r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n61 : Ext F_n00r62 339 0 2 :=
  (runD V_n00r62.down c_n00w188.down (by decide) (by decide))

private def F_n00r63 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (337, 3)]
private def I_n00r63 : List (ℕ × ℕ) := [(0, 1), (3, 466467340270122), (466467340270124, 466467340270125), (467878090420755, 467878090420756), (467878090420758, 934345430690877), (934345430690879, 934345430690880)]
private def V_n00r63 : PLift (RootOK F_n00r63 I_n00r63 = true) := ⟨by decide +kernel⟩
private def c_n00w189 : PLift ((go 2 F_n00r63 (pp F_n00r63) (ps F_n00r63) 339 0 I_n00r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n62 : Ext F_n00r63 339 0 2 :=
  (runD V_n00r63.down c_n00w189.down (by decide) (by decide))

private def c_n00w190 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 339 347 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r64 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (347, 1)]
private def I_n00r64 : List (ℕ × ℕ) := [(0, 1), (3, 4228430316), (4228430318, 4228430319), (4242017745, 4242017746), (4242017748, 8470448061), (8470448063, 8470448064)]
private def V_n00r64 : PLift (RootOK F_n00r64 I_n00r64 = true) := ⟨by decide +kernel⟩
private def c_n00w191 : PLift ((go 2 F_n00r64 (pp F_n00r64) (ps F_n00r64) 349 0 I_n00r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n63 : Ext F_n00r64 349 0 2 :=
  (runD V_n00r64.down c_n00w191.down (by decide) (by decide))

private def F_n00r65 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (347, 2)]
private def I_n00r65 : List (ℕ × ℕ) := [(0, 1), (3, 1467289661058), (1467289661060, 1467289661061), (1471980157515, 1471980157516), (1471980157518, 2939269818573), (2939269818575, 2939269818576)]
private def V_n00r65 : PLift (RootOK F_n00r65 I_n00r65 = true) := ⟨by decide +kernel⟩
private def c_n00w192 : PLift ((go 2 F_n00r65 (pp F_n00r65) (ps F_n00r65) 349 0 I_n00r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n64 : Ext F_n00r65 349 0 2 :=
  (runD V_n00r65.down c_n00w192.down (by decide) (by decide))

private def F_n00r66 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (347, 3)]
private def I_n00r66 : List (ℕ × ℕ) := [(0, 1), (3, 509149536728532), (509149536728534, 509149536728535), (510777114657705, 510777114657706), (510777114657708, 1019926651386237), (1019926651386239, 1019926651386240)]
private def V_n00r66 : PLift (RootOK F_n00r66 I_n00r66 = true) := ⟨by decide +kernel⟩
private def c_n00w193 : PLift ((go 2 F_n00r66 (pp F_n00r66) (ps F_n00r66) 349 0 I_n00r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n65 : Ext F_n00r66 349 0 2 :=
  (runD V_n00r66.down c_n00w193.down (by decide) (by decide))

private def F_n00r67 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (349, 1)]
private def I_n00r67 : List (ℕ × ℕ) := [(0, 1), (3, 4252661382), (4252661384, 4252661385), (4266467415, 4266467416), (4266467418, 8519128797), (8519128799, 8519128800)]
private def V_n00r67 : PLift (RootOK F_n00r67 I_n00r67 = true) := ⟨by decide +kernel⟩
private def c_n00w194 : PLift ((go 2 F_n00r67 (pp F_n00r67) (ps F_n00r67) 351 0 I_n00r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n66 : Ext F_n00r67 351 0 2 :=
  (runD V_n00r67.down c_n00w194.down (by decide) (by decide))

private def F_n00r68 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (349, 2)]
private def I_n00r68 : List (ℕ × ℕ) := [(0, 1), (3, 1484203163730), (1484203163732, 1484203163733), (1488997127835, 1488997127836), (1488997127838, 2973200291565), (2973200291567, 2973200291568)]
private def V_n00r68 : PLift (RootOK F_n00r68 I_n00r68 = true) := ⟨by decide +kernel⟩
private def c_n00w195 : PLift ((go 2 F_n00r68 (pp F_n00r68) (ps F_n00r68) 351 0 I_n00r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n67 : Ext F_n00r68 351 0 2 :=
  (runD V_n00r68.down c_n00w195.down (by decide) (by decide))

private def F_n00r69 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (349, 3)]
private def I_n00r69 : List (ℕ × ℕ) := [(0, 1), (3, 517986928483182), (517986928483184, 517986928483185), (519659997614415, 519659997614416), (519659997614418, 1037646926097597), (1037646926097599, 1037646926097600)]
private def V_n00r69 : PLift (RootOK F_n00r69 I_n00r69 = true) := ⟨by decide +kernel⟩
private def c_n00w196 : PLift ((go 2 F_n00r69 (pp F_n00r69) (ps F_n00r69) 351 0 I_n00r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n68 : Ext F_n00r69 351 0 2 :=
  (runD V_n00r69.down c_n00w196.down (by decide) (by decide))

private def c_n00w197 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 351 353 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r70 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (353, 1)]
private def I_n00r70 : List (ℕ × ℕ) := [(0, 1), (3, 4301123514), (4301123516, 4301123517), (4315366755, 4315366756), (4315366758, 8616490269), (8616490271, 8616490272)]
private def V_n00r70 : PLift (RootOK F_n00r70 I_n00r70 = true) := ⟨by decide +kernel⟩
private def c_n00w198 : PLift ((go 2 F_n00r70 (pp F_n00r70) (ps F_n00r70) 355 0 I_n00r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n69 : Ext F_n00r70 355 0 2 :=
  (runD V_n00r70.down c_n00w198.down (by decide) (by decide))

private def F_n00r71 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (353, 2)]
private def I_n00r71 : List (ℕ × ℕ) := [(0, 1), (3, 1518320941866), (1518320941868, 1518320941869), (1523324464515, 1523324464516), (1523324464518, 3041645406381), (3041645406383, 3041645406384)]
private def V_n00r71 : PLift (RootOK F_n00r71 I_n00r71 = true) := ⟨by decide +kernel⟩
private def c_n00w199 : PLift ((go 2 F_n00r71 (pp F_n00r71) (ps F_n00r71) 355 0 I_n00r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n70 : Ext F_n00r71 355 0 2 :=
  (runD V_n00r71.down c_n00w199.down (by decide) (by decide))

private def F_n00r72 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (353, 3)]
private def I_n00r72 : List (ℕ × ℕ) := [(0, 1), (3, 535967316820122), (535967316820124, 535967316820125), (537733535973795, 537733535973796), (537733535973798, 1073700852793917), (1073700852793919, 1073700852793920)]
private def V_n00r72 : PLift (RootOK F_n00r72 I_n00r72 = true) := ⟨by decide +kernel⟩
private def c_n00w200 : PLift ((go 2 F_n00r72 (pp F_n00r72) (ps F_n00r72) 355 0 I_n00r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n71 : Ext F_n00r72 355 0 2 :=
  (runD V_n00r72.down c_n00w200.down (by decide) (by decide))

private def c_n00w201 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 355 359 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r73 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (359, 1)]
private def I_n00r73 : List (ℕ × ℕ) := [(0, 1), (3, 4373816712), (4373816714, 4373816715), (4388715765, 4388715766), (4388715768, 8762532477), (8762532479, 8762532480)]
private def V_n00r73 : PLift (RootOK F_n00r73 I_n00r73 = true) := ⟨by decide +kernel⟩
private def c_n00w202 : PLift ((go 2 F_n00r73 (pp F_n00r73) (ps F_n00r73) 361 0 I_n00r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n72 : Ext F_n00r73 361 0 2 :=
  (runD V_n00r73.down c_n00w202.down (by decide) (by decide))

private def F_n00r74 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (359, 2)]
private def I_n00r74 : List (ℕ × ℕ) := [(0, 1), (3, 1570224541050), (1570224541052, 1570224541053), (1575548959635, 1575548959636), (1575548959638, 3145773500685), (3145773500687, 3145773500688)]
private def V_n00r74 : PLift (RootOK F_n00r74 I_n00r74 = true) := ⟨by decide +kernel⟩
private def c_n00w203 : PLift ((go 2 F_n00r74 (pp F_n00r74) (ps F_n00r74) 361 0 I_n00r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n73 : Ext F_n00r74 361 0 2 :=
  (runD V_n00r74.down c_n00w203.down (by decide) (by decide))

private def F_n00r75 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (359, 3)]
private def I_n00r75 : List (ℕ × ℕ) := [(0, 1), (3, 563710634578392), (563710634578394, 563710634578395), (565622076508965, 565622076508966), (565622076508968, 1129332711087357), (1129332711087359, 1129332711087360)]
private def V_n00r75 : PLift (RootOK F_n00r75 I_n00r75 = true) := ⟨by decide +kernel⟩
private def c_n00w204 : PLift ((go 2 F_n00r75 (pp F_n00r75) (ps F_n00r75) 361 0 I_n00r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n74 : Ext F_n00r75 361 0 2 :=
  (runD V_n00r75.down c_n00w204.down (by decide) (by decide))

private def c_n00w205 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 361 367 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r76 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (367, 1)]
private def I_n00r76 : List (ℕ × ℕ) := [(0, 1), (3, 4470740976), (4470740978, 4470740979), (4486514445, 4486514446), (4486514448, 8957255421), (8957255423, 8957255424)]
private def V_n00r76 : PLift (RootOK F_n00r76 I_n00r76 = true) := ⟨by decide +kernel⟩
private def c_n00w206 : PLift ((go 2 F_n00r76 (pp F_n00r76) (ps F_n00r76) 369 0 I_n00r76 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n75 : Ext F_n00r76 369 0 2 :=
  (runD V_n00r76.down c_n00w206.down (by decide) (by decide))

private def F_n00r77 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (367, 2)]
private def I_n00r77 : List (ℕ × ℕ) := [(0, 1), (3, 1640786279658), (1640786279660, 1640786279661), (1646550801315, 1646550801316), (1646550801318, 3287337080973), (3287337080975, 3287337080976)]
private def V_n00r77 : PLift (RootOK F_n00r77 I_n00r77 = true) := ⟨by decide +kernel⟩
private def c_n00w207 : PLift ((go 2 F_n00r77 (pp F_n00r77) (ps F_n00r77) 369 0 I_n00r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n76 : Ext F_n00r77 369 0 2 :=
  (runD V_n00r77.down c_n00w207.down (by decide) (by decide))

private def F_n00r78 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (367, 3)]
private def I_n00r78 : List (ℕ × ℕ) := [(0, 1), (3, 602168588975952), (602168588975954, 602168588975955), (604284144082605, 604284144082606), (604284144082608, 1206452733058557), (1206452733058559, 1206452733058560)]
private def V_n00r78 : PLift (RootOK F_n00r78 I_n00r78 = true) := ⟨by decide +kernel⟩
private def c_n00w208 : PLift ((go 2 F_n00r78 (pp F_n00r78) (ps F_n00r78) 369 0 I_n00r78 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n77 : Ext F_n00r78 369 0 2 :=
  (runD V_n00r78.down c_n00w208.down (by decide) (by decide))

private def c_n00w209 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 369 373 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r79 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (373, 1)]
private def I_n00r79 : List (ℕ × ℕ) := [(0, 1), (3, 4543434174), (4543434176, 4543434177), (4559863455, 4559863456), (4559863458, 9103297629), (9103297631, 9103297632)]
private def V_n00r79 : PLift (RootOK F_n00r79 I_n00r79 = true) := ⟨by decide +kernel⟩
private def c_n00w210 : PLift ((go 2 F_n00r79 (pp F_n00r79) (ps F_n00r79) 375 0 I_n00r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n78 : Ext F_n00r79 375 0 2 :=
  (runD V_n00r79.down c_n00w210.down (by decide) (by decide))

private def F_n00r80 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (373, 2)]
private def I_n00r80 : List (ℕ × ℕ) := [(0, 1), (3, 1694725288386), (1694725288388, 1694725288389), (1700829068715, 1700829068716), (1700829068718, 3395554357101), (3395554357103, 3395554357104)]
private def V_n00r80 : PLift (RootOK F_n00r80 I_n00r80 = true) := ⟨by decide +kernel⟩
private def c_n00w211 : PLift ((go 2 F_n00r80 (pp F_n00r80) (ps F_n00r80) 375 0 I_n00r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n79 : Ext F_n00r80 375 0 2 :=
  (runD V_n00r80.down c_n00w211.down (by decide) (by decide))

private def F_n00r81 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (373, 3)]
private def I_n00r81 : List (ℕ × ℕ) := [(0, 1), (3, 632132556909462), (632132556909464, 632132556909465), (634409242630695, 634409242630696), (634409242630698, 1266541799540157), (1266541799540159, 1266541799540160)]
private def V_n00r81 : PLift (RootOK F_n00r81 I_n00r81 = true) := ⟨by decide +kernel⟩
private def c_n00w212 : PLift ((go 2 F_n00r81 (pp F_n00r81) (ps F_n00r81) 375 0 I_n00r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n80 : Ext F_n00r81 375 0 2 :=
  (runD V_n00r81.down c_n00w212.down (by decide) (by decide))

private def c_n00w213 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 375 379 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r82 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (379, 1)]
private def I_n00r82 : List (ℕ × ℕ) := [(0, 1), (3, 4616127372), (4616127374, 4616127375), (4633212465, 4633212466), (4633212468, 9249339837), (9249339839, 9249339840)]
private def V_n00r82 : PLift (RootOK F_n00r82 I_n00r82 = true) := ⟨by decide +kernel⟩
private def c_n00w214 : PLift ((go 2 F_n00r82 (pp F_n00r82) (ps F_n00r82) 381 0 I_n00r82 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n81 : Ext F_n00r82 381 0 2 :=
  (runD V_n00r82.down c_n00w214.down (by decide) (by decide))

private def F_n00r83 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (379, 2)]
private def I_n00r83 : List (ℕ × ℕ) := [(0, 1), (3, 1749536615490), (1749536615492, 1749536615493), (1755987524235, 1755987524236), (1755987524238, 3505524139725), (3505524139727, 3505524139728)]
private def V_n00r83 : PLift (RootOK F_n00r83 I_n00r83 = true) := ⟨by decide +kernel⟩
private def c_n00w215 : PLift ((go 2 F_n00r83 (pp F_n00r83) (ps F_n00r83) 381 0 I_n00r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n82 : Ext F_n00r83 381 0 2 :=
  (runD V_n00r83.down c_n00w215.down (by decide) (by decide))

private def F_n00r84 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (379, 3)]
private def I_n00r84 : List (ℕ × ℕ) := [(0, 1), (3, 663074401612212), (663074401612214, 663074401612215), (665519271685065, 665519271685066), (665519271685068, 1328593673297277), (1328593673297279, 1328593673297280)]
private def V_n00r84 : PLift (RootOK F_n00r84 I_n00r84 = true) := ⟨by decide +kernel⟩
private def c_n00w216 : PLift ((go 2 F_n00r84 (pp F_n00r84) (ps F_n00r84) 381 0 I_n00r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n83 : Ext F_n00r84 381 0 2 :=
  (runD V_n00r84.down c_n00w216.down (by decide) (by decide))

private def c_n00w217 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 381 383 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r85 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (383, 1)]
private def I_n00r85 : List (ℕ × ℕ) := [(0, 1), (3, 4664589504), (4664589506, 4664589507), (4682111805, 4682111806), (4682111808, 9346701309), (9346701311, 9346701312)]
private def V_n00r85 : PLift (RootOK F_n00r85 I_n00r85 = true) := ⟨by decide +kernel⟩
private def c_n00w218 : PLift ((go 2 F_n00r85 (pp F_n00r85) (ps F_n00r85) 385 0 I_n00r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n84 : Ext F_n00r85 385 0 2 :=
  (runD V_n00r85.down c_n00w218.down (by decide) (by decide))

private def F_n00r86 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (383, 2)]
private def I_n00r86 : List (ℕ × ℕ) := [(0, 1), (3, 1786562121546), (1786562121548, 1786562121549), (1793248821315, 1793248821316), (1793248821318, 3579810942861), (3579810942863, 3579810942864)]
private def V_n00r86 : PLift (RootOK F_n00r86 I_n00r86 = true) := ⟨by decide +kernel⟩
private def c_n00w219 : PLift ((go 2 F_n00r86 (pp F_n00r86) (ps F_n00r86) 385 0 I_n00r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n85 : Ext F_n00r86 385 0 2 :=
  (runD V_n00r86.down c_n00w219.down (by decide) (by decide))

private def F_n00r87 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (383, 3)]
private def I_n00r87 : List (ℕ × ℕ) := [(0, 1), (3, 684253316893632), (684253316893634, 684253316893635), (686814298563645, 686814298563646), (686814298563648, 1371067615457277), (1371067615457279, 1371067615457280)]
private def V_n00r87 : PLift (RootOK F_n00r87 I_n00r87 = true) := ⟨by decide +kernel⟩
private def c_n00w220 : PLift ((go 2 F_n00r87 (pp F_n00r87) (ps F_n00r87) 385 0 I_n00r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n86 : Ext F_n00r87 385 0 2 :=
  (runD V_n00r87.down c_n00w220.down (by decide) (by decide))

private def c_n00w221 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 385 389 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r88 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (389, 1)]
private def I_n00r88 : List (ℕ × ℕ) := [(0, 1), (3, 4737282702), (4737282704, 4737282705), (4755460815, 4755460816), (4755460818, 9492743517), (9492743519, 9492743520)]
private def V_n00r88 : PLift (RootOK F_n00r88 I_n00r88 = true) := ⟨by decide +kernel⟩
private def c_n00w222 : PLift ((go 2 F_n00r88 (pp F_n00r88) (ps F_n00r88) 391 0 I_n00r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n87 : Ext F_n00r88 391 0 2 :=
  (runD V_n00r88.down c_n00w222.down (by decide) (by decide))

private def F_n00r89 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (389, 2)]
private def I_n00r89 : List (ℕ × ℕ) := [(0, 1), (3, 1842827312610), (1842827312612, 1842827312613), (1849874257035, 1849874257036), (1849874257038, 3692701569645), (3692701569647, 3692701569648)]
private def V_n00r89 : PLift (RootOK F_n00r89 I_n00r89 = true) := ⟨by decide +kernel⟩
private def c_n00w223 : PLift ((go 2 F_n00r89 (pp F_n00r89) (ps F_n00r89) 391 0 I_n00r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n88 : Ext F_n00r89 391 0 2 :=
  (runD V_n00r89.down c_n00w223.down (by decide) (by decide))

private def F_n00r90 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (389, 3)]
private def I_n00r90 : List (ℕ × ℕ) := [(0, 1), (3, 716859848946822), (716859848946824, 716859848946825), (719601085986615, 719601085986616), (719601085986618, 1436460934933437), (1436460934933439, 1436460934933440)]
private def V_n00r90 : PLift (RootOK F_n00r90 I_n00r90 = true) := ⟨by decide +kernel⟩
private def c_n00w224 : PLift ((go 2 F_n00r90 (pp F_n00r90) (ps F_n00r90) 391 0 I_n00r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n89 : Ext F_n00r90 391 0 2 :=
  (runD V_n00r90.down c_n00w224.down (by decide) (by decide))

private def c_n00w225 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 391 397 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r91 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (397, 1)]
private def I_n00r91 : List (ℕ × ℕ) := [(0, 1), (3, 4834206966), (4834206968, 4834206969), (4853259495, 4853259496), (4853259498, 9687466461), (9687466463, 9687466464)]
private def V_n00r91 : PLift (RootOK F_n00r91 I_n00r91 = true) := ⟨by decide +kernel⟩
private def c_n00w226 : PLift ((go 2 F_n00r91 (pp F_n00r91) (ps F_n00r91) 399 0 I_n00r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n90 : Ext F_n00r91 399 0 2 :=
  (runD V_n00r91.down c_n00w226.down (by decide) (by decide))

private def F_n00r92 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (397, 2)]
private def I_n00r92 : List (ℕ × ℕ) := [(0, 1), (3, 1919204507058), (1919204507060, 1919204507061), (1926744019515, 1926744019516), (1926744019518, 3845948526573), (3845948526575, 3845948526576)]
private def V_n00r92 : PLift (RootOK F_n00r92 I_n00r92 = true) := ⟨by decide +kernel⟩
private def c_n00w227 : PLift ((go 2 F_n00r92 (pp F_n00r92) (ps F_n00r92) 399 0 I_n00r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n91 : Ext F_n00r92 399 0 2 :=
  (runD V_n00r92.down c_n00w227.down (by decide) (by decide))

private def F_n00r93 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (397, 3)]
private def I_n00r93 : List (ℕ × ℕ) := [(0, 1), (3, 761924213643582), (761924213643584, 761924213643585), (764917375747455, 764917375747456), (764917375747458, 1526841589391037), (1526841589391039, 1526841589391040)]
private def V_n00r93 : PLift (RootOK F_n00r93 I_n00r93 = true) := ⟨by decide +kernel⟩
private def c_n00w228 : PLift ((go 2 F_n00r93 (pp F_n00r93) (ps F_n00r93) 399 0 I_n00r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n92 : Ext F_n00r93 399 0 2 :=
  (runD V_n00r93.down c_n00w228.down (by decide) (by decide))

private def c_n00w229 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 399 401 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r94 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (401, 1)]
private def I_n00r94 : List (ℕ × ℕ) := [(0, 1), (3, 4882669098), (4882669100, 4882669101), (4902158835, 4902158836), (4902158838, 9784827933), (9784827935, 9784827936)]
private def V_n00r94 : PLift (RootOK F_n00r94 I_n00r94 = true) := ⟨by decide +kernel⟩
private def c_n00w230 : PLift ((go 2 F_n00r94 (pp F_n00r94) (ps F_n00r94) 403 0 I_n00r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n93 : Ext F_n00r94 403 0 2 :=
  (runD V_n00r94.down c_n00w230.down (by decide) (by decide))

private def F_n00r95 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (401, 2)]
private def I_n00r95 : List (ℕ × ℕ) := [(0, 1), (3, 1957974649866), (1957974649868, 1957974649869), (1965765692835, 1965765692836), (1965765692838, 3923740342701), (3923740342703, 3923740342704)]
private def V_n00r95 : PLift (RootOK F_n00r95 I_n00r95 = true) := ⟨by decide +kernel⟩
private def c_n00w231 : PLift ((go 2 F_n00r95 (pp F_n00r95) (ps F_n00r95) 403 0 I_n00r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n94 : Ext F_n00r95 403 0 2 :=
  (runD V_n00r95.down c_n00w231.down (by decide) (by decide))

private def F_n00r96 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (401, 3)]
private def I_n00r96 : List (ℕ × ℕ) := [(0, 1), (3, 785147858937834), (785147858937836, 785147858937837), (788272042826835, 788272042826836), (788272042826838, 1573419901764669), (1573419901764671, 1573419901764672)]
private def V_n00r96 : PLift (RootOK F_n00r96 I_n00r96 = true) := ⟨by decide +kernel⟩
private def c_n00w232 : PLift ((go 2 F_n00r96 (pp F_n00r96) (ps F_n00r96) 403 0 I_n00r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n95 : Ext F_n00r96 403 0 2 :=
  (runD V_n00r96.down c_n00w232.down (by decide) (by decide))

private def c_n00w233 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 403 409 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r97 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (409, 1)]
private def I_n00r97 : List (ℕ × ℕ) := [(0, 1), (3, 4979593362), (4979593364, 4979593365), (4999957515, 4999957516), (4999957518, 9979550877), (9979550879, 9979550880)]
private def V_n00r97 : PLift (RootOK F_n00r97 I_n00r97 = true) := ⟨by decide +kernel⟩
private def c_n00w234 : PLift ((go 2 F_n00r97 (pp F_n00r97) (ps F_n00r97) 411 0 I_n00r97 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n96 : Ext F_n00r97 411 0 2 :=
  (runD V_n00r97.down c_n00w234.down (by decide) (by decide))

private def F_n00r98 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (409, 2)]
private def I_n00r98 : List (ℕ × ℕ) := [(0, 1), (3, 2036678026650), (2036678026652, 2036678026653), (2044982623635, 2044982623636), (2044982623638, 4081660650285), (4081660650287, 4081660650288)]
private def V_n00r98 : PLift (RootOK F_n00r98 I_n00r98 = true) := ⟨by decide +kernel⟩
private def c_n00w235 : PLift ((go 2 F_n00r98 (pp F_n00r98) (ps F_n00r98) 411 0 I_n00r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n97 : Ext F_n00r98 411 0 2 :=
  (runD V_n00r98.down c_n00w235.down (by decide) (by decide))

private def F_n00r99 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (409, 3)]
private def I_n00r99 : List (ℕ × ℕ) := [(0, 1), (3, 833001337241442), (833001337241444, 833001337241445), (836397893066715, 836397893066716), (836397893066718, 1669399230308157), (1669399230308159, 1669399230308160)]
private def V_n00r99 : PLift (RootOK F_n00r99 I_n00r99 = true) := ⟨by decide +kernel⟩
private def c_n00w236 : PLift ((go 2 F_n00r99 (pp F_n00r99) (ps F_n00r99) 411 0 I_n00r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n98 : Ext F_n00r99 411 0 2 :=
  (runD V_n00r99.down c_n00w236.down (by decide) (by decide))

private def c_n00w237 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 411 419 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r100 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (419, 1)]
private def I_n00r100 : List (ℕ × ℕ) := [(0, 1), (3, 5100748692), (5100748694, 5100748695), (5122205865, 5122205866), (5122205868, 10222954557), (10222954559, 10222954560)]
private def V_n00r100 : PLift (RootOK F_n00r100 I_n00r100 = true) := ⟨by decide +kernel⟩
private def c_n00w238 : PLift ((go 2 F_n00r100 (pp F_n00r100) (ps F_n00r100) 421 0 I_n00r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n99 : Ext F_n00r100 421 0 2 :=
  (runD V_n00r100.down c_n00w238.down (by decide) (by decide))

private def F_n00r101 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (419, 2)]
private def I_n00r101 : List (ℕ × ℕ) := [(0, 1), (3, 2137238043570), (2137238043572, 2137238043573), (2146204257435, 2146204257436), (2146204257438, 4283442301005), (4283442301007, 4283442301008)]
private def V_n00r101 : PLift (RootOK F_n00r101 I_n00r101 = true) := ⟨by decide +kernel⟩
private def c_n00w239 : PLift ((go 2 F_n00r101 (pp F_n00r101) (ps F_n00r101) 421 0 I_n00r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n100 : Ext F_n00r101 421 0 2 :=
  (runD V_n00r101.down c_n00w239.down (by decide) (by decide))

private def F_n00r102 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (419, 3)]
private def I_n00r102 : List (ℕ × ℕ) := [(0, 1), (3, 895502764597452), (895502764597454, 895502764597455), (899259583865265, 899259583865266), (899259583865268, 1794762348462717), (1794762348462719, 1794762348462720)]
private def V_n00r102 : PLift (RootOK F_n00r102 I_n00r102 = true) := ⟨by decide +kernel⟩
private def c_n00w240 : PLift ((go 2 F_n00r102 (pp F_n00r102) (ps F_n00r102) 421 0 I_n00r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n101 : Ext F_n00r102 421 0 2 :=
  (runD V_n00r102.down c_n00w240.down (by decide) (by decide))

private def F_n00r103 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (421, 1)]
private def I_n00r103 : List (ℕ × ℕ) := [(0, 1), (3, 5124979758), (5124979760, 5124979761), (5146655535, 5146655536), (5146655538, 10271635293), (10271635295, 10271635296)]
private def V_n00r103 : PLift (RootOK F_n00r103 I_n00r103 = true) := ⟨by decide +kernel⟩
private def c_n00w241 : PLift ((go 2 F_n00r103 (pp F_n00r103) (ps F_n00r103) 423 0 I_n00r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n102 : Ext F_n00r103 423 0 2 :=
  (runD V_n00r103.down c_n00w241.down (by decide) (by decide))

private def F_n00r104 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (421, 2)]
private def I_n00r104 : List (ℕ × ℕ) := [(0, 1), (3, 2157640819746), (2157640819748, 2157640819749), (2166741980235, 2166741980236), (2166741980238, 4324382799981), (4324382799983, 4324382799984)]
private def V_n00r104 : PLift (RootOK F_n00r104 I_n00r104 = true) := ⟨by decide +kernel⟩
private def c_n00w242 : PLift ((go 2 F_n00r104 (pp F_n00r104) (ps F_n00r104) 423 0 I_n00r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n103 : Ext F_n00r104 423 0 2 :=
  (runD V_n00r104.down c_n00w242.down (by decide) (by decide))

private def F_n00r105 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (421, 3)]
private def I_n00r105 : List (ℕ × ℕ) := [(0, 1), (3, 908366809454694), (908366809454696, 908366809454697), (912198373678935, 912198373678936), (912198373678938, 1820565183133629), (1820565183133631, 1820565183133632)]
private def V_n00r105 : PLift (RootOK F_n00r105 I_n00r105 = true) := ⟨by decide +kernel⟩
private def c_n00w243 : PLift ((go 2 F_n00r105 (pp F_n00r105) (ps F_n00r105) 423 0 I_n00r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n104 : Ext F_n00r105 423 0 2 :=
  (runD V_n00r105.down c_n00w243.down (by decide) (by decide))

private def c_n00w244 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 423 431 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r106 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (431, 1)]
private def I_n00r106 : List (ℕ × ℕ) := [(0, 1), (3, 5246135088), (5246135090, 5246135091), (5268903885, 5268903886), (5268903888, 10515038973), (10515038975, 10515038976)]
private def V_n00r106 : PLift (RootOK F_n00r106 I_n00r106 = true) := ⟨by decide +kernel⟩
private def c_n00w245 : PLift ((go 2 F_n00r106 (pp F_n00r106) (ps F_n00r106) 433 0 I_n00r106 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n105 : Ext F_n00r106 433 0 2 :=
  (runD V_n00r106.down c_n00w245.down (by decide) (by decide))

private def F_n00r107 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (431, 2)]
private def I_n00r107 : List (ℕ × ℕ) := [(0, 1), (3, 2261108564586), (2261108564588, 2261108564589), (2270897574435, 2270897574436), (2270897574438, 4532006139021), (4532006139023, 4532006139024)]
private def V_n00r107 : PLift (RootOK F_n00r107 I_n00r107 = true) := ⟨by decide +kernel⟩
private def c_n00w246 : PLift ((go 2 F_n00r107 (pp F_n00r107) (ps F_n00r107) 433 0 I_n00r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n106 : Ext F_n00r107 433 0 2 :=
  (runD V_n00r107.down c_n00w246.down (by decide) (by decide))

private def F_n00r108 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (431, 3)]
private def I_n00r108 : List (ℕ × ℕ) := [(0, 1), (3, 974537815678224), (974537815678226, 974537815678227), (978756854581485, 978756854581486), (978756854581488, 1953294670259709), (1953294670259711, 1953294670259712)]
private def V_n00r108 : PLift (RootOK F_n00r108 I_n00r108 = true) := ⟨by decide +kernel⟩
private def c_n00w247 : PLift ((go 2 F_n00r108 (pp F_n00r108) (ps F_n00r108) 433 0 I_n00r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n107 : Ext F_n00r108 433 0 2 :=
  (runD V_n00r108.down c_n00w247.down (by decide) (by decide))

private def F_n00r109 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (433, 1)]
private def I_n00r109 : List (ℕ × ℕ) := [(0, 1), (3, 5270366154), (5270366156, 5270366157), (5293353555, 5293353556), (5293353558, 10563719709), (10563719711, 10563719712)]
private def V_n00r109 : PLift (RootOK F_n00r109 I_n00r109 = true) := ⟨by decide +kernel⟩
private def c_n00w248 : PLift ((go 2 F_n00r109 (pp F_n00r109) (ps F_n00r109) 435 0 I_n00r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n108 : Ext F_n00r109 435 0 2 :=
  (runD V_n00r109.down c_n00w248.down (by decide) (by decide))

private def F_n00r110 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (433, 2)]
private def I_n00r110 : List (ℕ × ℕ) := [(0, 1), (3, 2282092886346), (2282092886348, 2282092886349), (2292022089315, 2292022089316), (2292022089318, 4574114975661), (4574114975663, 4574114975664)]
private def V_n00r110 : PLift (RootOK F_n00r110 I_n00r110 = true) := ⟨by decide +kernel⟩
private def c_n00w249 : PLift ((go 2 F_n00r110 (pp F_n00r110) (ps F_n00r110) 435 0 I_n00r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n109 : Ext F_n00r110 435 0 2 :=
  (runD V_n00r110.down c_n00w249.down (by decide) (by decide))

private def F_n00r111 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (433, 3)]
private def I_n00r111 : List (ℕ × ℕ) := [(0, 1), (3, 988146244129482), (988146244129484, 988146244129485), (992445564673395, 992445564673396), (992445564673398, 1980591808802877), (1980591808802879, 1980591808802880)]
private def V_n00r111 : PLift (RootOK F_n00r111 I_n00r111 = true) := ⟨by decide +kernel⟩
private def c_n00w250 : PLift ((go 2 F_n00r111 (pp F_n00r111) (ps F_n00r111) 435 0 I_n00r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n110 : Ext F_n00r111 435 0 2 :=
  (runD V_n00r111.down c_n00w250.down (by decide) (by decide))

private def c_n00w251 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 435 439 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r112 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (439, 1)]
private def I_n00r112 : List (ℕ × ℕ) := [(0, 1), (3, 5343059352), (5343059354, 5343059355), (5366702565, 5366702566), (5366702568, 10709761917), (10709761919, 10709761920)]
private def V_n00r112 : PLift (RootOK F_n00r112 I_n00r112 = true) := ⟨by decide +kernel⟩
private def c_n00w252 : PLift ((go 2 F_n00r112 (pp F_n00r112) (ps F_n00r112) 441 0 I_n00r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n111 : Ext F_n00r112 441 0 2 :=
  (runD V_n00r112.down c_n00w252.down (by decide) (by decide))

private def F_n00r113 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (439, 2)]
private def I_n00r113 : List (ℕ × ℕ) := [(0, 1), (3, 2345627397210), (2345627397212, 2345627397213), (2355982426035, 2355982426036), (2355982426038, 4701609823245), (4701609823247, 4701609823248)]
private def V_n00r113 : PLift (RootOK F_n00r113 I_n00r113 = true) := ⟨by decide +kernel⟩
private def c_n00w253 : PLift ((go 2 F_n00r113 (pp F_n00r113) (ps F_n00r113) 441 0 I_n00r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n112 : Ext F_n00r113 441 0 2 :=
  (runD V_n00r113.down c_n00w253.down (by decide) (by decide))

private def F_n00r114 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (439, 3)]
private def I_n00r114 : List (ℕ × ℕ) := [(0, 1), (3, 1029730451716872), (1029730451716874, 1029730451716875), (1034276285029365, 1034276285029366), (1034276285029368, 2064006736746237), (2064006736746239, 2064006736746240)]
private def V_n00r114 : PLift (RootOK F_n00r114 I_n00r114 = true) := ⟨by decide +kernel⟩
private def c_n00w254 : PLift ((go 2 F_n00r114 (pp F_n00r114) (ps F_n00r114) 441 0 I_n00r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n113 : Ext F_n00r114 441 0 2 :=
  (runD V_n00r114.down c_n00w254.down (by decide) (by decide))

private def c_n00w255 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 441 443 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r115 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (443, 1)]
private def I_n00r115 : List (ℕ × ℕ) := [(0, 1), (3, 5391521484), (5391521486, 5391521487), (5415601905, 5415601906), (5415601908, 10807123389), (10807123391, 10807123392)]
private def V_n00r115 : PLift (RootOK F_n00r115 I_n00r115 = true) := ⟨by decide +kernel⟩
private def c_n00w256 : PLift ((go 2 F_n00r115 (pp F_n00r115) (ps F_n00r115) 445 0 I_n00r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n114 : Ext F_n00r115 445 0 2 :=
  (runD V_n00r115.down c_n00w256.down (by decide) (by decide))

private def F_n00r116 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (443, 2)]
private def I_n00r116 : List (ℕ × ℕ) := [(0, 1), (3, 2388468359106), (2388468359108, 2388468359109), (2399111643915, 2399111643916), (2399111643918, 4787580003021), (4787580003023, 4787580003024)]
private def V_n00r116 : PLift (RootOK F_n00r116 I_n00r116 = true) := ⟨by decide +kernel⟩
private def c_n00w257 : PLift ((go 2 F_n00r116 (pp F_n00r116) (ps F_n00r116) 445 0 I_n00r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n115 : Ext F_n00r116 445 0 2 :=
  (runD V_n00r116.down c_n00w257.down (by decide) (by decide))

private def F_n00r117 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (443, 3)]
private def I_n00r117 : List (ℕ × ℕ) := [(0, 1), (3, 1058091507425652), (1058091507425654, 1058091507425655), (1062806458254345, 1062806458254346), (1062806458254348, 2120897965679997), (2120897965679999, 2120897965680000)]
private def V_n00r117 : PLift (RootOK F_n00r117 I_n00r117 = true) := ⟨by decide +kernel⟩
private def c_n00w258 : PLift ((go 2 F_n00r117 (pp F_n00r117) (ps F_n00r117) 445 0 I_n00r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n116 : Ext F_n00r117 445 0 2 :=
  (runD V_n00r117.down c_n00w258.down (by decide) (by decide))

private def c_n00w259 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 445 449 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r118 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (449, 1)]
private def I_n00r118 : List (ℕ × ℕ) := [(0, 1), (3, 5464214682), (5464214684, 5464214685), (5488950915, 5488950916), (5488950918, 10953165597), (10953165599, 10953165600)]
private def V_n00r118 : PLift (RootOK F_n00r118 I_n00r118 = true) := ⟨by decide +kernel⟩
private def c_n00w260 : PLift ((go 2 F_n00r118 (pp F_n00r118) (ps F_n00r118) 451 0 I_n00r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n117 : Ext F_n00r118 451 0 2 :=
  (runD V_n00r118.down c_n00w260.down (by decide) (by decide))

private def F_n00r119 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (449, 2)]
private def I_n00r119 : List (ℕ × ℕ) := [(0, 1), (3, 2453456733930), (2453456733932, 2453456733933), (2464538960835, 2464538960836), (2464538960838, 4917995694765), (4917995694767, 4917995694768)]
private def V_n00r119 : PLift (RootOK F_n00r119 I_n00r119 = true) := ⟨by decide +kernel⟩
private def c_n00w261 : PLift ((go 2 F_n00r119 (pp F_n00r119) (ps F_n00r119) 451 0 I_n00r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n118 : Ext F_n00r119 451 0 2 :=
  (runD V_n00r119.down c_n00w261.down (by decide) (by decide))

private def F_n00r120 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (449, 3)]
private def I_n00r120 : List (ℕ × ℕ) := [(0, 1), (3, 1101602097876282), (1101602097876284, 1101602097876285), (1106577993414915, 1106577993414916), (1106577993414918, 2208180091291197), (2208180091291199, 2208180091291200)]
private def V_n00r120 : PLift (RootOK F_n00r120 I_n00r120 = true) := ⟨by decide +kernel⟩
private def c_n00w262 : PLift ((go 2 F_n00r120 (pp F_n00r120) (ps F_n00r120) 451 0 I_n00r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n119 : Ext F_n00r120 451 0 2 :=
  (runD V_n00r120.down c_n00w262.down (by decide) (by decide))

private def c_n00w263 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 451 457 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r121 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (457, 1)]
private def I_n00r121 : List (ℕ × ℕ) := [(0, 1), (3, 5561138946), (5561138948, 5561138949), (5586749595, 5586749596), (5586749598, 11147888541), (11147888543, 11147888544)]
private def V_n00r121 : PLift (RootOK F_n00r121 I_n00r121 = true) := ⟨by decide +kernel⟩
private def c_n00w264 : PLift ((go 2 F_n00r121 (pp F_n00r121) (ps F_n00r121) 459 0 I_n00r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n120 : Ext F_n00r121 459 0 2 :=
  (runD V_n00r121.down c_n00w264.down (by decide) (by decide))

private def F_n00r122 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (457, 2)]
private def I_n00r122 : List (ℕ × ℕ) := [(0, 1), (3, 2541464840058), (2541464840060, 2541464840061), (2553144564915, 2553144564916), (2553144564918, 5094609404973), (5094609404975, 5094609404976)]
private def V_n00r122 : PLift (RootOK F_n00r122 I_n00r122 = true) := ⟨by decide +kernel⟩
private def c_n00w265 : PLift ((go 2 F_n00r122 (pp F_n00r122) (ps F_n00r122) 459 0 I_n00r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n121 : Ext F_n00r122 459 0 2 :=
  (runD V_n00r122.down c_n00w265.down (by decide) (by decide))

private def F_n00r123 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (457, 3)]
private def I_n00r123 : List (ℕ × ℕ) := [(0, 1), (3, 1161449456248242), (1161449456248244, 1161449456248245), (1166787066166155, 1166787066166156), (1166787066166158, 2328236522414397), (2328236522414399, 2328236522414400)]
private def V_n00r123 : PLift (RootOK F_n00r123 I_n00r123 = true) := ⟨by decide +kernel⟩
private def c_n00w266 : PLift ((go 2 F_n00r123 (pp F_n00r123) (ps F_n00r123) 459 0 I_n00r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n122 : Ext F_n00r123 459 0 2 :=
  (runD V_n00r123.down c_n00w266.down (by decide) (by decide))

private def c_n00w267 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 459 461 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r124 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (461, 1)]
private def I_n00r124 : List (ℕ × ℕ) := [(0, 1), (3, 5609601078), (5609601080, 5609601081), (5635648935, 5635648936), (5635648938, 11245250013), (11245250015, 11245250016)]
private def V_n00r124 : PLift (RootOK F_n00r124 I_n00r124 = true) := ⟨by decide +kernel⟩
private def c_n00w268 : PLift ((go 2 F_n00r124 (pp F_n00r124) (ps F_n00r124) 463 0 I_n00r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n123 : Ext F_n00r124 463 0 2 :=
  (runD V_n00r124.down c_n00w268.down (by decide) (by decide))

private def F_n00r125 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (461, 2)]
private def I_n00r125 : List (ℕ × ℕ) := [(0, 1), (3, 2586050438706), (2586050438708, 2586050438709), (2598034159035, 2598034159036), (2598034159038, 5184084597741), (5184084597743, 5184084597744)]
private def V_n00r125 : PLift (RootOK F_n00r125 I_n00r125 = true) := ⟨by decide +kernel⟩
private def c_n00w269 : PLift ((go 2 F_n00r125 (pp F_n00r125) (ps F_n00r125) 463 0 I_n00r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n124 : Ext F_n00r125 463 0 2 :=
  (runD V_n00r125.down c_n00w269.down (by decide) (by decide))

private def F_n00r126 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (461, 3)]
private def I_n00r126 : List (ℕ × ℕ) := [(0, 1), (3, 1192169276585214), (1192169276585216, 1192169276585217), (1197693747315135, 1197693747315136), (1197693747315138, 2389863023900349), (2389863023900351, 2389863023900352)]
private def V_n00r126 : PLift (RootOK F_n00r126 I_n00r126 = true) := ⟨by decide +kernel⟩
private def c_n00w270 : PLift ((go 2 F_n00r126 (pp F_n00r126) (ps F_n00r126) 463 0 I_n00r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n125 : Ext F_n00r126 463 0 2 :=
  (runD V_n00r126.down c_n00w270.down (by decide) (by decide))

private def F_n00r127 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (463, 1)]
private def I_n00r127 : List (ℕ × ℕ) := [(0, 1), (3, 5633832144), (5633832146, 5633832147), (5660098605, 5660098606), (5660098608, 11293930749), (11293930751, 11293930752)]
private def V_n00r127 : PLift (RootOK F_n00r127 I_n00r127 = true) := ⟨by decide +kernel⟩
private def c_n00w271 : PLift ((go 2 F_n00r127 (pp F_n00r127) (ps F_n00r127) 465 0 I_n00r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n126 : Ext F_n00r127 465 0 2 :=
  (runD V_n00r127.down c_n00w271.down (by decide) (by decide))

private def F_n00r128 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (463, 2)]
private def I_n00r128 : List (ℕ × ℕ) := [(0, 1), (3, 2608488624426), (2608488624428, 2608488624429), (2620625654115, 2620625654116), (2620625654118, 5229114278541), (5229114278543, 5229114278544)]
private def V_n00r128 : PLift (RootOK F_n00r128 I_n00r128 = true) := ⟨by decide +kernel⟩
private def c_n00w272 : PLift ((go 2 F_n00r128 (pp F_n00r128) (ps F_n00r128) 465 0 I_n00r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n127 : Ext F_n00r128 465 0 2 :=
  (runD V_n00r128.down c_n00w272.down (by decide) (by decide))

private def F_n00r129 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (463, 3)]
private def I_n00r129 : List (ℕ × ℕ) := [(0, 1), (3, 1207730257450992), (1207730257450994, 1207730257450995), (1213349677855245, 1213349677855246), (1213349677855248, 2421079935306237), (2421079935306239, 2421079935306240)]
private def V_n00r129 : PLift (RootOK F_n00r129 I_n00r129 = true) := ⟨by decide +kernel⟩
private def c_n00w273 : PLift ((go 2 F_n00r129 (pp F_n00r129) (ps F_n00r129) 465 0 I_n00r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n128 : Ext F_n00r129 465 0 2 :=
  (runD V_n00r129.down c_n00w273.down (by decide) (by decide))

private def c_n00w274 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 465 467 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r130 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (467, 1)]
private def I_n00r130 : List (ℕ × ℕ) := [(0, 1), (3, 5682294276), (5682294278, 5682294279), (5708997945, 5708997946), (5708997948, 11391292221), (11391292223, 11391292224)]
private def V_n00r130 : PLift (RootOK F_n00r130 I_n00r130 = true) := ⟨by decide +kernel⟩
private def c_n00w275 : PLift ((go 2 F_n00r130 (pp F_n00r130) (ps F_n00r130) 469 0 I_n00r130 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n129 : Ext F_n00r130 469 0 2 :=
  (runD V_n00r130.down c_n00w275.down (by decide) (by decide))

private def F_n00r131 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (467, 2)]
private def I_n00r131 : List (ℕ × ℕ) := [(0, 1), (3, 2653655768658), (2653655768660, 2653655768661), (2666102040315, 2666102040316), (2666102040318, 5319757808973), (5319757808975, 5319757808976)]
private def V_n00r131 : PLift (RootOK F_n00r131 I_n00r131 = true) := ⟨by decide +kernel⟩
private def c_n00w276 : PLift ((go 2 F_n00r131 (pp F_n00r131) (ps F_n00r131) 469 0 I_n00r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n130 : Ext F_n00r131 469 0 2 :=
  (runD V_n00r131.down c_n00w276.down (by decide) (by decide))

private def F_n00r132 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (467, 3)]
private def I_n00r132 : List (ℕ × ℕ) := [(0, 1), (3, 1239257268305052), (1239257268305054, 1239257268305055), (1245069652827105, 1245069652827106), (1245069652827108, 2484326921132157), (2484326921132159, 2484326921132160)]
private def V_n00r132 : PLift (RootOK F_n00r132 I_n00r132 = true) := ⟨by decide +kernel⟩
private def c_n00w277 : PLift ((go 2 F_n00r132 (pp F_n00r132) (ps F_n00r132) 469 0 I_n00r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n131 : Ext F_n00r132 469 0 2 :=
  (runD V_n00r132.down c_n00w277.down (by decide) (by decide))

private def c_n00w278 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 469 479 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r133 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (479, 1)]
private def I_n00r133 : List (ℕ × ℕ) := [(0, 1), (3, 5827680672), (5827680674, 5827680675), (5855695965, 5855695966), (5855695968, 11683376637), (11683376639, 11683376640)]
private def V_n00r133 : PLift (RootOK F_n00r133 I_n00r133 = true) := ⟨by decide +kernel⟩
private def c_n00w279 : PLift ((go 2 F_n00r133 (pp F_n00r133) (ps F_n00r133) 481 0 I_n00r133 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n132 : Ext F_n00r133 481 0 2 :=
  (runD V_n00r133.down c_n00w279.down (by decide) (by decide))

private def F_n00r134 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (479, 2)]
private def I_n00r134 : List (ℕ × ℕ) := [(0, 1), (3, 2791483383690), (2791483383692, 2791483383693), (2804878367235, 2804878367236), (2804878367238, 5596361750925), (5596361750927, 5596361750928)]
private def V_n00r134 : PLift (RootOK F_n00r134 I_n00r134 = true) := ⟨by decide +kernel⟩
private def c_n00w280 : PLift ((go 2 F_n00r134 (pp F_n00r134) (ps F_n00r134) 481 0 I_n00r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n133 : Ext F_n00r134 481 0 2 :=
  (runD V_n00r134.down c_n00w280.down (by decide) (by decide))

private def F_n00r135 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (479, 3)]
private def I_n00r135 : List (ℕ × ℕ) := [(0, 1), (3, 1337120565129312), (1337120565129314, 1337120565129315), (1343536737905565, 1343536737905566), (1343536737905568, 2680657303034877), (2680657303034879, 2680657303034880)]
private def V_n00r135 : PLift (RootOK F_n00r135 I_n00r135 = true) := ⟨by decide +kernel⟩
private def c_n00w281 : PLift ((go 2 F_n00r135 (pp F_n00r135) (ps F_n00r135) 481 0 I_n00r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n134 : Ext F_n00r135 481 0 2 :=
  (runD V_n00r135.down c_n00w281.down (by decide) (by decide))

private def c_n00w282 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 481 487 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r136 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (487, 1)]
private def I_n00r136 : List (ℕ × ℕ) := [(0, 1), (3, 5924604936), (5924604938, 5924604939), (5953494645, 5953494646), (5953494648, 11878099581), (11878099583, 11878099584)]
private def V_n00r136 : PLift (RootOK F_n00r136 I_n00r136 = true) := ⟨by decide +kernel⟩
private def c_n00w283 : PLift ((go 2 F_n00r136 (pp F_n00r136) (ps F_n00r136) 489 0 I_n00r136 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n135 : Ext F_n00r136 489 0 2 :=
  (runD V_n00r136.down c_n00w283.down (by decide) (by decide))

private def F_n00r137 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (487, 2)]
private def I_n00r137 : List (ℕ × ℕ) := [(0, 1), (3, 2885306945658), (2885306945660, 2885306945661), (2899351892115, 2899351892116), (2899351892118, 5784658837773), (5784658837775, 5784658837776)]
private def V_n00r137 : PLift (RootOK F_n00r137 I_n00r137 = true) := ⟨by decide +kernel⟩
private def c_n00w284 : PLift ((go 2 F_n00r137 (pp F_n00r137) (ps F_n00r137) 489 0 I_n00r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n136 : Ext F_n00r137 489 0 2 :=
  (runD V_n00r137.down c_n00w284.down (by decide) (by decide))

private def F_n00r138 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (487, 3)]
private def I_n00r138 : List (ℕ × ℕ) := [(0, 1), (3, 1405144506877272), (1405144506877274, 1405144506877275), (1411984371460005, 1411984371460006), (1411984371460008, 2817128878337277), (2817128878337279, 2817128878337280)]
private def V_n00r138 : PLift (RootOK F_n00r138 I_n00r138 = true) := ⟨by decide +kernel⟩
private def c_n00w285 : PLift ((go 2 F_n00r138 (pp F_n00r138) (ps F_n00r138) 489 0 I_n00r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n137 : Ext F_n00r138 489 0 2 :=
  (runD V_n00r138.down c_n00w285.down (by decide) (by decide))

private def c_n00w286 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 489 491 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r139 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (491, 1)]
private def I_n00r139 : List (ℕ × ℕ) := [(0, 1), (3, 5973067068), (5973067070, 5973067071), (6002393985, 6002393986), (6002393988, 11975461053), (11975461055, 11975461056)]
private def V_n00r139 : PLift (RootOK F_n00r139 I_n00r139 = true) := ⟨by decide +kernel⟩
private def c_n00w287 : PLift ((go 2 F_n00r139 (pp F_n00r139) (ps F_n00r139) 493 0 I_n00r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n138 : Ext F_n00r139 493 0 2 :=
  (runD V_n00r139.down c_n00w287.down (by decide) (by decide))

private def F_n00r140 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (491, 2)]
private def I_n00r140 : List (ℕ × ℕ) := [(0, 1), (3, 2932800272226), (2932800272228, 2932800272229), (2947175446635, 2947175446636), (2947175446638, 5879975718861), (5879975718863, 5879975718864)]
private def V_n00r140 : PLift (RootOK F_n00r140 I_n00r140 = true) := ⟨by decide +kernel⟩
private def c_n00w288 : PLift ((go 2 F_n00r140 (pp F_n00r140) (ps F_n00r140) 493 0 I_n00r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n139 : Ext F_n00r140 493 0 2 :=
  (runD V_n00r140.down c_n00w288.down (by decide) (by decide))

private def F_n00r141 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (491, 3)]
private def I_n00r141 : List (ℕ × ℕ) := [(0, 1), (3, 1440004958004804), (1440004958004806, 1440004958004807), (1447063144297785, 1447063144297786), (1447063144297788, 2887068102302589), (2887068102302591, 2887068102302592)]
private def V_n00r141 : PLift (RootOK F_n00r141 I_n00r141 = true) := ⟨by decide +kernel⟩
private def c_n00w289 : PLift ((go 2 F_n00r141 (pp F_n00r141) (ps F_n00r141) 493 0 I_n00r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n140 : Ext F_n00r141 493 0 2 :=
  (runD V_n00r141.down c_n00w289.down (by decide) (by decide))

private def c_n00w290 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 493 499 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r142 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (499, 1)]
private def I_n00r142 : List (ℕ × ℕ) := [(0, 1), (3, 6069991332), (6069991334, 6069991335), (6100192665, 6100192666), (6100192668, 12170183997), (12170183999, 12170184000)]
private def V_n00r142 : PLift (RootOK F_n00r142 I_n00r142 = true) := ⟨by decide +kernel⟩
private def c_n00w291 : PLift ((go 2 F_n00r142 (pp F_n00r142) (ps F_n00r142) 501 0 I_n00r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n141 : Ext F_n00r142 501 0 2 :=
  (runD V_n00r142.down c_n00w291.down (by decide) (by decide))

private def F_n00r143 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (499, 2)]
private def I_n00r143 : List (ℕ × ℕ) := [(0, 1), (3, 3028950016530), (3028950016532, 3028950016533), (3043996139835, 3043996139836), (3043996139838, 6072946156365), (6072946156367, 6072946156368)]
private def V_n00r143 : PLift (RootOK F_n00r143 I_n00r143 = true) := ⟨by decide +kernel⟩
private def c_n00w292 : PLift ((go 2 F_n00r143 (pp F_n00r143) (ps F_n00r143) 501 0 I_n00r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n142 : Ext F_n00r143 501 0 2 :=
  (runD V_n00r143.down c_n00w292.down (by decide) (by decide))

private def F_n00r144 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (499, 3)]
private def I_n00r144 : List (ℕ × ℕ) := [(0, 1), (3, 1511446082590332), (1511446082590334, 1511446082590335), (1518954073777665, 1518954073777666), (1518954073777668, 3030400156367997), (3030400156367999, 3030400156368000)]
private def V_n00r144 : PLift (RootOK F_n00r144 I_n00r144 = true) := ⟨by decide +kernel⟩
private def c_n00w293 : PLift ((go 2 F_n00r144 (pp F_n00r144) (ps F_n00r144) 501 0 I_n00r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n143 : Ext F_n00r144 501 0 2 :=
  (runD V_n00r144.down c_n00w293.down (by decide) (by decide))

private def c_n00w294 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 501 503 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r145 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (503, 1)]
private def I_n00r145 : List (ℕ × ℕ) := [(0, 1), (3, 6118453464), (6118453466, 6118453467), (6149092005, 6149092006), (6149092008, 12267545469), (12267545471, 12267545472)]
private def V_n00r145 : PLift (RootOK F_n00r145 I_n00r145 = true) := ⟨by decide +kernel⟩
private def c_n00w295 : PLift ((go 2 F_n00r145 (pp F_n00r145) (ps F_n00r145) 505 0 I_n00r145 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n144 : Ext F_n00r145 505 0 2 :=
  (runD V_n00r145.down c_n00w295.down (by decide) (by decide))

private def F_n00r146 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (503, 2)]
private def I_n00r146 : List (ℕ × ℕ) := [(0, 1), (3, 3077606434266), (3077606434268, 3077606434269), (3092993278515, 3092993278516), (3092993278518, 6170599712781), (6170599712783, 6170599712784)]
private def V_n00r146 : PLift (RootOK F_n00r146 I_n00r146 = true) := ⟨by decide +kernel⟩
private def c_n00w296 : PLift ((go 2 F_n00r146 (pp F_n00r146) (ps F_n00r146) 505 0 I_n00r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n145 : Ext F_n00r146 505 0 2 :=
  (runD V_n00r146.down c_n00w296.down (by decide) (by decide))

private def F_n00r147 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (503, 3)]
private def I_n00r147 : List (ℕ × ℕ) := [(0, 1), (3, 1548036060777672), (1548036060777674, 1548036060777675), (1555775619093045, 1555775619093046), (1555775619093048, 3103811679870717), (3103811679870719, 3103811679870720)]
private def V_n00r147 : PLift (RootOK F_n00r147 I_n00r147 = true) := ⟨by decide +kernel⟩
private def c_n00w297 : PLift ((go 2 F_n00r147 (pp F_n00r147) (ps F_n00r147) 505 0 I_n00r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n146 : Ext F_n00r147 505 0 2 :=
  (runD V_n00r147.down c_n00w297.down (by decide) (by decide))

private def c_n00w298 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 505 509 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r148 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (509, 1)]
private def I_n00r148 : List (ℕ × ℕ) := [(0, 1), (3, 6191146662), (6191146664, 6191146665), (6222441015, 6222441016), (6222441018, 12413587677), (12413587679, 12413587680)]
private def V_n00r148 : PLift (RootOK F_n00r148 I_n00r148 = true) := ⟨by decide +kernel⟩
private def c_n00w299 : PLift ((go 2 F_n00r148 (pp F_n00r148) (ps F_n00r148) 511 0 I_n00r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n147 : Ext F_n00r148 511 0 2 :=
  (runD V_n00r148.down c_n00w299.down (by decide) (by decide))

private def F_n00r149 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (509, 2)]
private def I_n00r149 : List (ℕ × ℕ) := [(0, 1), (3, 3151317992850), (3151317992852, 3151317992853), (3167222476635, 3167222476636), (3167222476638, 6318540469485), (6318540469487, 6318540469488)]
private def V_n00r149 : PLift (RootOK F_n00r149 I_n00r149 = true) := ⟨by decide +kernel⟩
private def c_n00w300 : PLift ((go 2 F_n00r149 (pp F_n00r149) (ps F_n00r149) 511 0 I_n00r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n148 : Ext F_n00r149 511 0 2 :=
  (runD V_n00r149.down c_n00w300.down (by decide) (by decide))

private def F_n00r150 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (509, 3)]
private def I_n00r150 : List (ℕ × ℕ) := [(0, 1), (3, 1604020882702542), (1604020882702544, 1604020882702545), (1612116240607215, 1612116240607216), (1612116240607218, 3216137123309757), (3216137123309759, 3216137123309760)]
private def V_n00r150 : PLift (RootOK F_n00r150 I_n00r150 = true) := ⟨by decide +kernel⟩
private def c_n00w301 : PLift ((go 2 F_n00r150 (pp F_n00r150) (ps F_n00r150) 511 0 I_n00r150 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n149 : Ext F_n00r150 511 0 2 :=
  (runD V_n00r150.down c_n00w301.down (by decide) (by decide))

private def c_n00w302 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 511 521 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r151 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (521, 1)]
private def I_n00r151 : List (ℕ × ℕ) := [(0, 1), (3, 6336533058), (6336533060, 6336533061), (6369139035, 6369139036), (6369139038, 12705672093), (12705672095, 12705672096)]
private def V_n00r151 : PLift (RootOK F_n00r151 I_n00r151 = true) := ⟨by decide +kernel⟩
private def c_n00w303 : PLift ((go 2 F_n00r151 (pp F_n00r151) (ps F_n00r151) 523 0 I_n00r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n150 : Ext F_n00r151 523 0 2 :=
  (runD V_n00r151.down c_n00w303.down (by decide) (by decide))

private def F_n00r152 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (521, 2)]
private def I_n00r152 : List (ℕ × ℕ) := [(0, 1), (3, 3301358065146), (3301358065148, 3301358065149), (3318321437235, 3318321437236), (3318321437238, 6619679502381), (6619679502383, 6619679502384)]
private def V_n00r152 : PLift (RootOK F_n00r152 I_n00r152 = true) := ⟨by decide +kernel⟩
private def c_n00w304 : PLift ((go 2 F_n00r152 (pp F_n00r152) (ps F_n00r152) 523 0 I_n00r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n151 : Ext F_n00r152 523 0 2 :=
  (runD V_n00r152.down c_n00w304.down (by decide) (by decide))

private def F_n00r153 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (521, 3)]
private def I_n00r153 : List (ℕ × ℕ) := [(0, 1), (3, 1720007576282994), (1720007576282996, 1720007576282997), (1728845468799435, 1728845468799436), (1728845468799438, 3448853045082429), (3448853045082431, 3448853045082432)]
private def V_n00r153 : PLift (RootOK F_n00r153 I_n00r153 = true) := ⟨by decide +kernel⟩
private def c_n00w305 : PLift ((go 2 F_n00r153 (pp F_n00r153) (ps F_n00r153) 523 0 I_n00r153 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n152 : Ext F_n00r153 523 0 2 :=
  (runD V_n00r153.down c_n00w305.down (by decide) (by decide))

private def F_n00r154 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (523, 1)]
private def I_n00r154 : List (ℕ × ℕ) := [(0, 1), (3, 6360764124), (6360764126, 6360764127), (6393588705, 6393588706), (6393588708, 12754352829), (12754352831, 12754352832)]
private def V_n00r154 : PLift (RootOK F_n00r154 I_n00r154 = true) := ⟨by decide +kernel⟩
private def c_n00w306 : PLift ((go 2 F_n00r154 (pp F_n00r154) (ps F_n00r154) 525 0 I_n00r154 [[377, 373, 259, 64, 35, 30, 20, 39]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n153 : Ext F_n00r154 525 0 2 :=
  (runD V_n00r154.down c_n00w306.down (by decide) (by decide))

private def F_n00r155 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (523, 2)]
private def I_n00r155 : List (ℕ × ℕ) := [(0, 1), (3, 3326703978786), (3326703978788, 3326703978789), (3343846892715, 3343846892716), (3343846892718, 6670550871501), (6670550871503, 6670550871504)]
private def V_n00r155 : PLift (RootOK F_n00r155 I_n00r155 = true) := ⟨by decide +kernel⟩
private def c_n00w307 : PLift ((go 2 F_n00r155 (pp F_n00r155) (ps F_n00r155) 525 0 I_n00r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n154 : Ext F_n00r155 525 0 2 :=
  (runD V_n00r155.down c_n00w307.down (by decide) (by decide))

private def F_n00r156 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (197, 2), (523, 3)]
private def I_n00r156 : List (ℕ × ℕ) := [(0, 1), (3, 1739866205247012), (1739866205247014, 1739866205247015), (1748831924889945, 1748831924889946), (1748831924889948, 3488698130136957), (3488698130136959, 3488698130136960)]
private def V_n00r156 : PLift (RootOK F_n00r156 I_n00r156 = true) := ⟨by decide +kernel⟩
private def c_n00w308 : PLift ((go 2 F_n00r156 (pp F_n00r156) (ps F_n00r156) 525 0 I_n00r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n155 : Ext F_n00r156 525 0 2 :=
  (runD V_n00r156.down c_n00w308.down (by decide) (by decide))

private def c_n00w309 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 525 547 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w310 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 547 557 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w311 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 557 563 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w312 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 563 569 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w313 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 569 571 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w314 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 571 577 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w315 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 577 587 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w316 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 587 599 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w317 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 599 607 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w318 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 607 619 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w319 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 619 661 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w320 : PLift ((go 3 F_n00r0 (pp F_n00r0) (ps F_n00r0) 661 0 I_n00r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n156 : Ext F_n00r0 199 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n00r0.down c_n00w0.down (by decide) (by decide)) (ext_split (ext_peel (p := 223) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n0, n00n1, n00n2]) (by decide)) (runD V_n00r0.down c_n00w80.down (by decide) (by decide)))) (ext_split (ext_peel (p := 227) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n3, n00n4, n00n5]) (by decide)) (ext_split (ext_peel (p := 229) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n6, n00n7, n00n8]) (by decide)) (runD V_n00r0.down c_n00w108.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 233) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n9, n00n10, n00n11]) (by decide)) (ext_split (runD V_n00r0.down c_n00w116.down (by decide) (by decide)) (ext_peel (p := 239) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n12, n00n13, n00n14]) (by decide)))) (ext_split (ext_split (ext_peel (p := 241) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n15, n00n16, n00n17]) (by decide)) (runD V_n00r0.down c_n00w129.down (by decide) (by decide))) (ext_split (ext_peel (p := 251) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n18, n00n19, n00n20]) (by decide)) (runD V_n00r0.down c_n00w135.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 257) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n21, n00n22, n00n23]) (by decide)) (ext_split (runD V_n00r0.down c_n00w140.down (by decide) (by decide)) (ext_peel (p := 263) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n24, n00n25, n00n26]) (by decide)))) (ext_split (runD V_n00r0.down c_n00w145.down (by decide) (by decide)) (ext_split (ext_peel (p := 269) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n27, n00n28, n00n29]) (by decide)) (ext_peel (p := 271) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n30, n00n31, n00n32]) (by decide))))) (ext_split (ext_split (runD V_n00r0.down c_n00w152.down (by decide) (by decide)) (ext_split (ext_peel (p := 277) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n33, n00n34, n00n35]) (by decide)) (runD V_n00r0.down c_n00w156.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 281) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n36, n00n37, n00n38]) (by decide)) (ext_peel (p := 283) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n39, n00n40, n00n41]) (by decide))) (ext_split (runD V_n00r0.down c_n00w163.down (by decide) (by decide)) (ext_peel (p := 293) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n42, n00n43, n00n44]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n00r0.down c_n00w167.down (by decide) (by decide)) (ext_split (ext_peel (p := 307) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n45, n00n46, n00n47]) (by decide)) (runD V_n00r0.down c_n00w171.down (by decide) (by decide)))) (ext_split (ext_peel (p := 311) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n48, n00n49, n00n50]) (by decide)) (ext_split (ext_peel (p := 313) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n51, n00n52, n00n53]) (by decide)) (runD V_n00r0.down c_n00w178.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 317) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n54, n00n55, n00n56]) (by decide)) (ext_split (runD V_n00r0.down c_n00w182.down (by decide) (by decide)) (ext_peel (p := 331) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n57, n00n58, n00n59]) (by decide)))) (ext_split (ext_split (runD V_n00r0.down c_n00w186.down (by decide) (by decide)) (ext_peel (p := 337) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n60, n00n61, n00n62]) (by decide))) (ext_split (runD V_n00r0.down c_n00w190.down (by decide) (by decide)) (ext_peel (p := 347) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n63, n00n64, n00n65]) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 349) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n66, n00n67, n00n68]) (by decide)) (ext_split (runD V_n00r0.down c_n00w197.down (by decide) (by decide)) (ext_peel (p := 353) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n69, n00n70, n00n71]) (by decide)))) (ext_split (ext_split (runD V_n00r0.down c_n00w201.down (by decide) (by decide)) (ext_peel (p := 359) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n72, n00n73, n00n74]) (by decide))) (ext_split (runD V_n00r0.down c_n00w205.down (by decide) (by decide)) (ext_peel (p := 367) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n75, n00n76, n00n77]) (by decide))))) (ext_split (ext_split (runD V_n00r0.down c_n00w209.down (by decide) (by decide)) (ext_split (ext_peel (p := 373) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n78, n00n79, n00n80]) (by decide)) (runD V_n00r0.down c_n00w213.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 379) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n81, n00n82, n00n83]) (by decide)) (runD V_n00r0.down c_n00w217.down (by decide) (by decide))) (ext_split (ext_peel (p := 383) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n84, n00n85, n00n86]) (by decide)) (runD V_n00r0.down c_n00w221.down (by decide) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 389) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n87, n00n88, n00n89]) (by decide)) (ext_split (runD V_n00r0.down c_n00w225.down (by decide) (by decide)) (ext_peel (p := 397) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n90, n00n91, n00n92]) (by decide)))) (ext_split (runD V_n00r0.down c_n00w229.down (by decide) (by decide)) (ext_split (ext_peel (p := 401) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n93, n00n94, n00n95]) (by decide)) (runD V_n00r0.down c_n00w233.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 409) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n96, n00n97, n00n98]) (by decide)) (ext_split (runD V_n00r0.down c_n00w237.down (by decide) (by decide)) (ext_peel (p := 419) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n99, n00n100, n00n101]) (by decide)))) (ext_split (ext_split (ext_peel (p := 421) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n102, n00n103, n00n104]) (by decide)) (runD V_n00r0.down c_n00w244.down (by decide) (by decide))) (ext_split (ext_peel (p := 431) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n105, n00n106, n00n107]) (by decide)) (ext_peel (p := 433) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n108, n00n109, n00n110]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n00r0.down c_n00w251.down (by decide) (by decide)) (ext_split (ext_peel (p := 439) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n111, n00n112, n00n113]) (by decide)) (runD V_n00r0.down c_n00w255.down (by decide) (by decide)))) (ext_split (ext_peel (p := 443) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n114, n00n115, n00n116]) (by decide)) (ext_split (runD V_n00r0.down c_n00w259.down (by decide) (by decide)) (ext_peel (p := 449) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n117, n00n118, n00n119]) (by decide))))) (ext_split (ext_split (runD V_n00r0.down c_n00w263.down (by decide) (by decide)) (ext_split (ext_peel (p := 457) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n120, n00n121, n00n122]) (by decide)) (runD V_n00r0.down c_n00w267.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 461) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n123, n00n124, n00n125]) (by decide)) (ext_peel (p := 463) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n126, n00n127, n00n128]) (by decide))) (ext_split (runD V_n00r0.down c_n00w274.down (by decide) (by decide)) (ext_peel (p := 467) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n129, n00n130, n00n131]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n00r0.down c_n00w278.down (by decide) (by decide)) (ext_split (ext_peel (p := 479) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n132, n00n133, n00n134]) (by decide)) (runD V_n00r0.down c_n00w282.down (by decide) (by decide)))) (ext_split (ext_peel (p := 487) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n135, n00n136, n00n137]) (by decide)) (ext_split (runD V_n00r0.down c_n00w286.down (by decide) (by decide)) (ext_peel (p := 491) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n138, n00n139, n00n140]) (by decide))))) (ext_split (ext_split (runD V_n00r0.down c_n00w290.down (by decide) (by decide)) (ext_split (ext_peel (p := 499) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n141, n00n142, n00n143]) (by decide)) (runD V_n00r0.down c_n00w294.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 503) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n144, n00n145, n00n146]) (by decide)) (runD V_n00r0.down c_n00w298.down (by decide) (by decide))) (ext_split (ext_peel (p := 509) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n147, n00n148, n00n149]) (by decide)) (runD V_n00r0.down c_n00w302.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 521) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n150, n00n151, n00n152]) (by decide)) (ext_split (ext_peel (p := 523) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n153, n00n154, n00n155]) (by decide)) (runD V_n00r0.down c_n00w309.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n00r0.down c_n00w310.down (by decide) (by decide)) (runD V_n00r0.down c_n00w311.down (by decide) (by decide))) (ext_split (runD V_n00r0.down c_n00w312.down (by decide) (by decide)) (runD V_n00r0.down c_n00w313.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n00r0.down c_n00w314.down (by decide) (by decide)) (ext_split (runD V_n00r0.down c_n00w315.down (by decide) (by decide)) (runD V_n00r0.down c_n00w316.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n00r0.down c_n00w317.down (by decide) (by decide)) (runD V_n00r0.down c_n00w318.down (by decide) (by decide))) (ext_split (runD V_n00r0.down c_n00w319.down (by decide) (by decide)) (runD V_n00r0.down c_n00w320.down (by decide) (by decide)))))))))

private def F_n00r157 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1)]
private def I_n00r157 : List (ℕ × ℕ) := [(0, 1), (3, 95484), (95486, 95487), (96705, 96706), (96708, 192189), (192191, 192192)]
private def V_n00r157 : PLift (RootOK F_n00r157 I_n00r157 = true) := ⟨by decide +kernel⟩
private def c_n00w321 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 309 311 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r158 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (311, 1)]
private def I_n00r158 : List (ℕ × ℕ) := [(0, 1), (3, 29888646), (29888648, 29888649), (30075255, 30075256), (30075258, 59963901), (59963903, 59963904)]
private def V_n00r158 : PLift (RootOK F_n00r158 I_n00r158 = true) := ⟨by decide +kernel⟩
private def c_n00w322 : PLift ((go 2 F_n00r158 (pp F_n00r158) (ps F_n00r158) 313 0 I_n00r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n157 : Ext F_n00r158 313 0 2 :=
  (runD V_n00r158.down c_n00w322.down (by decide) (by decide))

private def F_n00r159 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (311, 2)]
private def I_n00r159 : List (ℕ × ℕ) := [(0, 1), (3, 9295562028), (9295562030, 9295562031), (9353404305, 9353404306), (9353404308, 18648966333), (18648966335, 18648966336)]
private def V_n00r159 : PLift (RootOK F_n00r159 I_n00r159 = true) := ⟨by decide +kernel⟩
private def c_n00w323 : PLift ((go 2 F_n00r159 (pp F_n00r159) (ps F_n00r159) 313 0 I_n00r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n158 : Ext F_n00r159 313 0 2 :=
  (runD V_n00r159.down c_n00w323.down (by decide) (by decide))

private def F_n00r160 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (311, 3)]
private def I_n00r160 : List (ℕ × ℕ) := [(0, 1), (3, 2890919983830), (2890919983832, 2890919983833), (2908908738855, 2908908738856), (2908908738858, 5799828722685), (5799828722687, 5799828722688)]
private def V_n00r160 : PLift (RootOK F_n00r160 I_n00r160 = true) := ⟨by decide +kernel⟩
private def c_n00w324 : PLift ((go 2 F_n00r160 (pp F_n00r160) (ps F_n00r160) 313 0 I_n00r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n159 : Ext F_n00r160 313 0 2 :=
  (runD V_n00r160.down c_n00w324.down (by decide) (by decide))

private def F_n00r161 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (311, 4)]
private def I_n00r161 : List (ℕ × ℕ) := [(0, 1), (3, 899076115164252), (899076115164254, 899076115164255), (904670617783905, 904670617783906), (904670617783908, 1803746732948157), (1803746732948159, 1803746732948160)]
private def V_n00r161 : PLift (RootOK F_n00r161 I_n00r161 = true) := ⟨by decide +kernel⟩
private def c_n00w325 : PLift ((go 2 F_n00r161 (pp F_n00r161) (ps F_n00r161) 313 0 I_n00r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n160 : Ext F_n00r161 313 0 2 :=
  (runD V_n00r161.down c_n00w325.down (by decide) (by decide))

private def F_n00r162 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (313, 1)]
private def I_n00r162 : List (ℕ × ℕ) := [(0, 1), (3, 30079620), (30079622, 30079623), (30268665, 30268666), (30268668, 60348285), (60348287, 60348288)]
private def V_n00r162 : PLift (RootOK F_n00r162 I_n00r162 = true) := ⟨by decide +kernel⟩
private def c_n00w326 : PLift ((go 2 F_n00r162 (pp F_n00r162) (ps F_n00r162) 315 0 I_n00r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n161 : Ext F_n00r162 315 0 2 :=
  (runD V_n00r162.down c_n00w326.down (by decide) (by decide))

private def F_n00r163 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (313, 2)]
private def I_n00r163 : List (ℕ × ℕ) := [(0, 1), (3, 9415114188), (9415114190, 9415114191), (9474092145, 9474092146), (9474092148, 18889206333), (18889206335, 18889206336)]
private def V_n00r163 : PLift (RootOK F_n00r163 I_n00r163 = true) := ⟨by decide +kernel⟩
private def c_n00w327 : PLift ((go 2 F_n00r163 (pp F_n00r163) (ps F_n00r163) 315 0 I_n00r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n162 : Ext F_n00r163 315 0 2 :=
  (runD V_n00r163.down c_n00w327.down (by decide) (by decide))

private def F_n00r164 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (313, 3)]
private def I_n00r164 : List (ℕ × ℕ) := [(0, 1), (3, 2946930933972), (2946930933974, 2946930933975), (2965390841385, 2965390841386), (2965390841388, 5912321775357), (5912321775359, 5912321775360)]
private def V_n00r164 : PLift (RootOK F_n00r164 I_n00r164 = true) := ⟨by decide +kernel⟩
private def c_n00w328 : PLift ((go 2 F_n00r164 (pp F_n00r164) (ps F_n00r164) 315 0 I_n00r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n163 : Ext F_n00r164 315 0 2 :=
  (runD V_n00r164.down c_n00w328.down (by decide) (by decide))

private def F_n00r165 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (313, 4)]
private def I_n00r165 : List (ℕ × ℕ) := [(0, 1), (3, 922389382526364), (922389382526366, 922389382526367), (928167333353505, 928167333353506), (928167333353508, 1850556715879869), (1850556715879871, 1850556715879872)]
private def V_n00r165 : PLift (RootOK F_n00r165 I_n00r165 = true) := ⟨by decide +kernel⟩
private def c_n00w329 : PLift ((go 2 F_n00r165 (pp F_n00r165) (ps F_n00r165) 315 0 I_n00r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n164 : Ext F_n00r165 315 0 2 :=
  (runD V_n00r165.down c_n00w329.down (by decide) (by decide))

private def c_n00w330 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 315 317 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r166 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (317, 1)]
private def I_n00r166 : List (ℕ × ℕ) := [(0, 1), (3, 30461568), (30461570, 30461571), (30655485, 30655486), (30655488, 61117053), (61117055, 61117056)]
private def V_n00r166 : PLift (RootOK F_n00r166 I_n00r166 = true) := ⟨by decide +kernel⟩
private def c_n00w331 : PLift ((go 2 F_n00r166 (pp F_n00r166) (ps F_n00r166) 319 0 I_n00r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n165 : Ext F_n00r166 319 0 2 :=
  (runD V_n00r166.down c_n00w331.down (by decide) (by decide))

private def F_n00r167 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (317, 2)]
private def I_n00r167 : List (ℕ × ℕ) := [(0, 1), (3, 9656510196), (9656510198, 9656510199), (9717788745, 9717788746), (9717788748, 19374298941), (19374298943, 19374298944)]
private def V_n00r167 : PLift (RootOK F_n00r167 I_n00r167 = true) := ⟨by decide +kernel⟩
private def c_n00w332 : PLift ((go 2 F_n00r167 (pp F_n00r167) (ps F_n00r167) 319 0 I_n00r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n166 : Ext F_n00r167 319 0 2 :=
  (runD V_n00r167.down c_n00w332.down (by decide) (by decide))

private def F_n00r168 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (317, 3)]
private def I_n00r168 : List (ℕ × ℕ) := [(0, 1), (3, 3061113925272), (3061113925274, 3061113925275), (3080539032165, 3080539032166), (3080539032168, 6141652957437), (6141652957439, 6141652957440)]
private def V_n00r168 : PLift (RootOK F_n00r168 I_n00r168 = true) := ⟨by decide +kernel⟩
private def c_n00w333 : PLift ((go 2 F_n00r168 (pp F_n00r168) (ps F_n00r168) 319 0 I_n00r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n167 : Ext F_n00r168 319 0 2 :=
  (runD V_n00r168.down c_n00w333.down (by decide) (by decide))

private def F_n00r169 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (317, 4)]
private def I_n00r169 : List (ℕ × ℕ) := [(0, 1), (3, 970373114504364), (970373114504366, 970373114504367), (976530873196305, 976530873196306), (976530873196308, 1946903987700669), (1946903987700671, 1946903987700672)]
private def V_n00r169 : PLift (RootOK F_n00r169 I_n00r169 = true) := ⟨by decide +kernel⟩
private def c_n00w334 : PLift ((go 2 F_n00r169 (pp F_n00r169) (ps F_n00r169) 319 0 I_n00r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n168 : Ext F_n00r169 319 0 2 :=
  (runD V_n00r169.down c_n00w334.down (by decide) (by decide))

private def c_n00w335 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 319 331 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r170 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (331, 1)]
private def I_n00r170 : List (ℕ × ℕ) := [(0, 1), (3, 31798386), (31798388, 31798389), (32009355, 32009356), (32009358, 63807741), (63807743, 63807744)]
private def V_n00r170 : PLift (RootOK F_n00r170 I_n00r170 = true) := ⟨by decide +kernel⟩
private def c_n00w336 : PLift ((go 2 F_n00r170 (pp F_n00r170) (ps F_n00r170) 333 0 I_n00r170 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n169 : Ext F_n00r170 333 0 2 :=
  (runD V_n00r170.down c_n00w336.down (by decide) (by decide))

private def F_n00r171 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (331, 2)]
private def I_n00r171 : List (ℕ × ℕ) := [(0, 1), (3, 10525458948), (10525458950, 10525458951), (10595096505, 10595096506), (10595096508, 21120555453), (21120555455, 21120555456)]
private def V_n00r171 : PLift (RootOK F_n00r171 I_n00r171 = true) := ⟨by decide +kernel⟩
private def c_n00w337 : PLift ((go 2 F_n00r171 (pp F_n00r171) (ps F_n00r171) 333 0 I_n00r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n170 : Ext F_n00r171 333 0 2 :=
  (runD V_n00r171.down c_n00w337.down (by decide) (by decide))

private def F_n00r172 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (331, 3)]
private def I_n00r172 : List (ℕ × ℕ) := [(0, 1), (3, 3483927104970), (3483927104972, 3483927104973), (3506976943155, 3506976943156), (3506976943158, 6990904048125), (6990904048127, 6990904048128)]
private def V_n00r172 : PLift (RootOK F_n00r172 I_n00r172 = true) := ⟨by decide +kernel⟩
private def c_n00w338 : PLift ((go 2 F_n00r172 (pp F_n00r172) (ps F_n00r172) 333 0 I_n00r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n171 : Ext F_n00r172 333 0 2 :=
  (runD V_n00r172.down c_n00w338.down (by decide) (by decide))

private def F_n00r173 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (331, 4)]
private def I_n00r173 : List (ℕ × ℕ) := [(0, 1), (3, 1153179871938252), (1153179871938254, 1153179871938255), (1160809368184305, 1160809368184306), (1160809368184308, 2313989240122557), (2313989240122559, 2313989240122560)]
private def V_n00r173 : PLift (RootOK F_n00r173 I_n00r173 = true) := ⟨by decide +kernel⟩
private def c_n00w339 : PLift ((go 2 F_n00r173 (pp F_n00r173) (ps F_n00r173) 333 0 I_n00r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n172 : Ext F_n00r173 333 0 2 :=
  (runD V_n00r173.down c_n00w339.down (by decide) (by decide))

private def c_n00w340 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 333 337 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r174 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (337, 1)]
private def I_n00r174 : List (ℕ × ℕ) := [(0, 1), (3, 32371308), (32371310, 32371311), (32589585, 32589586), (32589588, 64960893), (64960895, 64960896)]
private def V_n00r174 : PLift (RootOK F_n00r174 I_n00r174 = true) := ⟨by decide +kernel⟩
private def c_n00w341 : PLift ((go 2 F_n00r174 (pp F_n00r174) (ps F_n00r174) 339 0 I_n00r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n173 : Ext F_n00r174 339 0 2 :=
  (runD V_n00r174.down c_n00w341.down (by decide) (by decide))

private def F_n00r175 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (337, 2)]
private def I_n00r175 : List (ℕ × ℕ) := [(0, 1), (3, 10909323996), (10909323998, 10909323999), (10982690145, 10982690146), (10982690148, 21892014141), (21892014143, 21892014144)]
private def V_n00r175 : PLift (RootOK F_n00r175 I_n00r175 = true) := ⟨by decide +kernel⟩
private def c_n00w342 : PLift ((go 2 F_n00r175 (pp F_n00r175) (ps F_n00r175) 339 0 I_n00r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n174 : Ext F_n00r175 339 0 2 :=
  (runD V_n00r175.down c_n00w342.down (by decide) (by decide))

private def F_n00r176 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (337, 3)]
private def I_n00r176 : List (ℕ × ℕ) := [(0, 1), (3, 3676442379852), (3676442379854, 3676442379855), (3701166578865, 3701166578866), (3701166578868, 7377608958717), (7377608958719, 7377608958720)]
private def V_n00r176 : PLift (RootOK F_n00r176 I_n00r176 = true) := ⟨by decide +kernel⟩
private def c_n00w343 : PLift ((go 2 F_n00r176 (pp F_n00r176) (ps F_n00r176) 339 0 I_n00r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n175 : Ext F_n00r176 339 0 2 :=
  (runD V_n00r176.down c_n00w343.down (by decide) (by decide))

private def F_n00r177 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (337, 4)]
private def I_n00r177 : List (ℕ × ℕ) := [(0, 1), (3, 1238961082203324), (1238961082203326, 1238961082203327), (1247293137077505, 1247293137077506), (1247293137077508, 2486254219280829), (2486254219280831, 2486254219280832)]
private def V_n00r177 : PLift (RootOK F_n00r177 I_n00r177 = true) := ⟨by decide +kernel⟩
private def c_n00w344 : PLift ((go 2 F_n00r177 (pp F_n00r177) (ps F_n00r177) 339 0 I_n00r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n176 : Ext F_n00r177 339 0 2 :=
  (runD V_n00r177.down c_n00w344.down (by decide) (by decide))

private def c_n00w345 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 339 347 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r178 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (347, 1)]
private def I_n00r178 : List (ℕ × ℕ) := [(0, 1), (3, 33326178), (33326180, 33326181), (33556635, 33556636), (33556638, 66882813), (66882815, 66882816)]
private def V_n00r178 : PLift (RootOK F_n00r178 I_n00r178 = true) := ⟨by decide +kernel⟩
private def c_n00w346 : PLift ((go 2 F_n00r178 (pp F_n00r178) (ps F_n00r178) 349 0 I_n00r178 [[221, 86, 45, 39, 58, 31, 25, 7, 1, 0]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n177 : Ext F_n00r178 349 0 2 :=
  (runD V_n00r178.down c_n00w346.down (by decide) (by decide))

private def F_n00r179 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (347, 2)]
private def I_n00r179 : List (ℕ × ℕ) := [(0, 1), (3, 11564376996), (11564376998, 11564376999), (11644152345, 11644152346), (11644152348, 23208529341), (23208529343, 23208529344)]
private def V_n00r179 : PLift (RootOK F_n00r179 I_n00r179 = true) := ⟨by decide +kernel⟩
private def c_n00w347 : PLift ((go 2 F_n00r179 (pp F_n00r179) (ps F_n00r179) 349 0 I_n00r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n178 : Ext F_n00r179 349 0 2 :=
  (runD V_n00r179.down c_n00w347.down (by decide) (by decide))

private def F_n00r180 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (347, 3)]
private def I_n00r180 : List (ℕ × ℕ) := [(0, 1), (3, 4012839010842), (4012839010844, 4012839010845), (4040520863715, 4040520863716), (4040520863718, 8053359874557), (8053359874559, 8053359874560)]
private def V_n00r180 : PLift (RootOK F_n00r180 I_n00r180 = true) := ⟨by decide +kernel⟩
private def c_n00w348 : PLift ((go 2 F_n00r180 (pp F_n00r180) (ps F_n00r180) 349 0 I_n00r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n179 : Ext F_n00r180 349 0 2 :=
  (runD V_n00r180.down c_n00w348.down (by decide) (by decide))

private def F_n00r181 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (347, 4)]
private def I_n00r181 : List (ℕ × ℕ) := [(0, 1), (3, 1392455136955404), (1392455136955406, 1392455136955407), (1402060739709105, 1402060739709106), (1402060739709108, 2794515876664509), (2794515876664511, 2794515876664512)]
private def V_n00r181 : PLift (RootOK F_n00r181 I_n00r181 = true) := ⟨by decide +kernel⟩
private def c_n00w349 : PLift ((go 2 F_n00r181 (pp F_n00r181) (ps F_n00r181) 349 0 I_n00r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n180 : Ext F_n00r181 349 0 2 :=
  (runD V_n00r181.down c_n00w349.down (by decide) (by decide))

private def F_n00r182 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (349, 1)]
private def I_n00r182 : List (ℕ × ℕ) := [(0, 1), (3, 33517152), (33517154, 33517155), (33750045, 33750046), (33750048, 67267197), (67267199, 67267200)]
private def V_n00r182 : PLift (RootOK F_n00r182 I_n00r182 = true) := ⟨by decide +kernel⟩
private def c_n00w350 : PLift ((go 2 F_n00r182 (pp F_n00r182) (ps F_n00r182) 351 0 I_n00r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n181 : Ext F_n00r182 351 0 2 :=
  (runD V_n00r182.down c_n00w350.down (by decide) (by decide))

private def F_n00r183 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (349, 2)]
private def I_n00r183 : List (ℕ × ℕ) := [(0, 1), (3, 11697679284), (11697679286, 11697679287), (11778765705, 11778765706), (11778765708, 23476444989), (23476444991, 23476444992)]
private def V_n00r183 : PLift (RootOK F_n00r183 I_n00r183 = true) := ⟨by decide +kernel⟩
private def c_n00w351 : PLift ((go 2 F_n00r183 (pp F_n00r183) (ps F_n00r183) 351 0 I_n00r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n182 : Ext F_n00r183 351 0 2 :=
  (runD V_n00r183.down c_n00w351.down (by decide) (by decide))

private def F_n00r184 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (349, 3)]
private def I_n00r184 : List (ℕ × ℕ) := [(0, 1), (3, 4082490263352), (4082490263354, 4082490263355), (4110789231045, 4110789231046), (4110789231048, 8193279494397), (8193279494399, 8193279494400)]
private def V_n00r184 : PLift (RootOK F_n00r184 I_n00r184 = true) := ⟨by decide +kernel⟩
private def c_n00w352 : PLift ((go 2 F_n00r184 (pp F_n00r184) (ps F_n00r184) 351 0 I_n00r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n183 : Ext F_n00r184 351 0 2 :=
  (runD V_n00r184.down c_n00w352.down (by decide) (by decide))

private def F_n00r185 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (349, 4)]
private def I_n00r185 : List (ℕ × ℕ) := [(0, 1), (3, 1424789102103084), (1424789102103086, 1424789102103087), (1434665441634705, 1434665441634706), (1434665441634708, 2859454543737789), (2859454543737791, 2859454543737792)]
private def V_n00r185 : PLift (RootOK F_n00r185 I_n00r185 = true) := ⟨by decide +kernel⟩
private def c_n00w353 : PLift ((go 2 F_n00r185 (pp F_n00r185) (ps F_n00r185) 351 0 I_n00r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n184 : Ext F_n00r185 351 0 2 :=
  (runD V_n00r185.down c_n00w353.down (by decide) (by decide))

private def c_n00w354 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 351 353 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r186 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (353, 1)]
private def I_n00r186 : List (ℕ × ℕ) := [(0, 1), (3, 33899100), (33899102, 33899103), (34136865, 34136866), (34136868, 68035965), (68035967, 68035968)]
private def V_n00r186 : PLift (RootOK F_n00r186 I_n00r186 = true) := ⟨by decide +kernel⟩
private def c_n00w355 : PLift ((go 2 F_n00r186 (pp F_n00r186) (ps F_n00r186) 355 0 I_n00r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n185 : Ext F_n00r186 355 0 2 :=
  (runD V_n00r186.down c_n00w355.down (by decide) (by decide))

private def F_n00r187 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (353, 2)]
private def I_n00r187 : List (ℕ × ℕ) := [(0, 1), (3, 11966575548), (11966575550, 11966575551), (12050313345, 12050313346), (12050313348, 24016888893), (24016888895, 24016888896)]
private def V_n00r187 : PLift (RootOK F_n00r187 I_n00r187 = true) := ⟨by decide +kernel⟩
private def c_n00w356 : PLift ((go 2 F_n00r187 (pp F_n00r187) (ps F_n00r187) 355 0 I_n00r187 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n186 : Ext F_n00r187 355 0 2 :=
  (runD V_n00r187.down c_n00w356.down (by decide) (by decide))

private def F_n00r188 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (353, 3)]
private def I_n00r188 : List (ℕ × ℕ) := [(0, 1), (3, 4224201361692), (4224201361694, 4224201361695), (4253760610785, 4253760610786), (4253760610788, 8477961972477), (8477961972479, 8477961972480)]
private def V_n00r188 : PLift (RootOK F_n00r188 I_n00r188 = true) := ⟨by decide +kernel⟩
private def c_n00w357 : PLift ((go 2 F_n00r188 (pp F_n00r188) (ps F_n00r188) 355 0 I_n00r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n187 : Ext F_n00r188 355 0 2 :=
  (runD V_n00r188.down c_n00w357.down (by decide) (by decide))

private def F_n00r189 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (353, 4)]
private def I_n00r189 : List (ℕ × ℕ) := [(0, 1), (3, 1491143080870524), (1491143080870526, 1491143080870527), (1501577495607105, 1501577495607106), (1501577495607108, 2992720576477629), (2992720576477631, 2992720576477632)]
private def V_n00r189 : PLift (RootOK F_n00r189 I_n00r189 = true) := ⟨by decide +kernel⟩
private def c_n00w358 : PLift ((go 2 F_n00r189 (pp F_n00r189) (ps F_n00r189) 355 0 I_n00r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n188 : Ext F_n00r189 355 0 2 :=
  (runD V_n00r189.down c_n00w358.down (by decide) (by decide))

private def c_n00w359 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 355 359 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r190 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (359, 1)]
private def I_n00r190 : List (ℕ × ℕ) := [(0, 1), (3, 34472022), (34472024, 34472025), (34717095, 34717096), (34717098, 69189117), (69189119, 69189120)]
private def V_n00r190 : PLift (RootOK F_n00r190 I_n00r190 = true) := ⟨by decide +kernel⟩
private def c_n00w360 : PLift ((go 2 F_n00r190 (pp F_n00r190) (ps F_n00r190) 361 0 I_n00r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n189 : Ext F_n00r190 361 0 2 :=
  (runD V_n00r190.down c_n00w360.down (by decide) (by decide))

private def F_n00r191 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (359, 2)]
private def I_n00r191 : List (ℕ × ℕ) := [(0, 1), (3, 12375649164), (12375649166, 12375649167), (12463437105, 12463437106), (12463437108, 24839086269), (24839086271, 24839086272)]
private def V_n00r191 : PLift (RootOK F_n00r191 I_n00r191 = true) := ⟨by decide +kernel⟩
private def c_n00w361 : PLift ((go 2 F_n00r191 (pp F_n00r191) (ps F_n00r191) 361 0 I_n00r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n190 : Ext F_n00r191 361 0 2 :=
  (runD V_n00r191.down c_n00w361.down (by decide) (by decide))

private def F_n00r192 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (359, 3)]
private def I_n00r192 : List (ℕ × ℕ) := [(0, 1), (3, 4442858243142), (4442858243144, 4442858243145), (4474373920695, 4474373920696), (4474373920698, 8917232163837), (8917232163839, 8917232163840)]
private def V_n00r192 : PLift (RootOK F_n00r192 I_n00r192 = true) := ⟨by decide +kernel⟩
private def c_n00w362 : PLift ((go 2 F_n00r192 (pp F_n00r192) (ps F_n00r192) 361 0 I_n00r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n191 : Ext F_n00r192 361 0 2 :=
  (runD V_n00r192.down c_n00w362.down (by decide) (by decide))

private def F_n00r193 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (359, 4)]
private def I_n00r193 : List (ℕ × ℕ) := [(0, 1), (3, 1594986109481244), (1594986109481246, 1594986109481247), (1606300237529505, 1606300237529506), (1606300237529508, 3201286347010749), (3201286347010751, 3201286347010752)]
private def V_n00r193 : PLift (RootOK F_n00r193 I_n00r193 = true) := ⟨by decide +kernel⟩
private def c_n00w363 : PLift ((go 2 F_n00r193 (pp F_n00r193) (ps F_n00r193) 361 0 I_n00r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n192 : Ext F_n00r193 361 0 2 :=
  (runD V_n00r193.down c_n00w363.down (by decide) (by decide))

private def c_n00w364 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 361 367 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r194 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (367, 1)]
private def I_n00r194 : List (ℕ × ℕ) := [(0, 1), (3, 35235918), (35235920, 35235921), (35490735, 35490736), (35490738, 70726653), (70726655, 70726656)]
private def V_n00r194 : PLift (RootOK F_n00r194 I_n00r194 = true) := ⟨by decide +kernel⟩
private def c_n00w365 : PLift ((go 2 F_n00r194 (pp F_n00r194) (ps F_n00r194) 369 0 I_n00r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n193 : Ext F_n00r194 369 0 2 :=
  (runD V_n00r194.down c_n00w365.down (by decide) (by decide))

private def F_n00r195 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (367, 2)]
private def I_n00r195 : List (ℕ × ℕ) := [(0, 1), (3, 12931775196), (12931775198, 12931775199), (13025099745, 13025099746), (13025099748, 25956874941), (25956874943, 25956874944)]
private def V_n00r195 : PLift (RootOK F_n00r195 I_n00r195 = true) := ⟨by decide +kernel⟩
private def c_n00w366 : PLift ((go 2 F_n00r195 (pp F_n00r195) (ps F_n00r195) 369 0 I_n00r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n194 : Ext F_n00r195 369 0 2 :=
  (runD V_n00r195.down c_n00w366.down (by decide) (by decide))

private def F_n00r196 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (367, 3)]
private def I_n00r196 : List (ℕ × ℕ) := [(0, 1), (3, 4745961690222), (4745961690224, 4745961690225), (4780211606415, 4780211606416), (4780211606418, 9526173296637), (9526173296639, 9526173296640)]
private def V_n00r196 : PLift (RootOK F_n00r196 I_n00r196 = true) := ⟨by decide +kernel⟩
private def c_n00w367 : PLift ((go 2 F_n00r196 (pp F_n00r196) (ps F_n00r196) 369 0 I_n00r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n195 : Ext F_n00r196 369 0 2 :=
  (runD V_n00r196.down c_n00w367.down (by decide) (by decide))

private def F_n00r197 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (367, 4)]
private def I_n00r197 : List (ℕ × ℕ) := [(0, 1), (3, 1741767940504764), (1741767940504766, 1741767940504767), (1754337659554305, 1754337659554306), (1754337659554308, 3496105600059069), (3496105600059071, 3496105600059072)]
private def V_n00r197 : PLift (RootOK F_n00r197 I_n00r197 = true) := ⟨by decide +kernel⟩
private def c_n00w368 : PLift ((go 2 F_n00r197 (pp F_n00r197) (ps F_n00r197) 369 0 I_n00r197 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n196 : Ext F_n00r197 369 0 2 :=
  (runD V_n00r197.down c_n00w368.down (by decide) (by decide))

private def c_n00w369 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 369 373 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r198 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (373, 1)]
private def I_n00r198 : List (ℕ × ℕ) := [(0, 1), (3, 35808840), (35808842, 35808843), (36070965, 36070966), (36070968, 71879805), (71879807, 71879808)]
private def V_n00r198 : PLift (RootOK F_n00r198 I_n00r198 = true) := ⟨by decide +kernel⟩
private def c_n00w370 : PLift ((go 2 F_n00r198 (pp F_n00r198) (ps F_n00r198) 375 0 I_n00r198 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n197 : Ext F_n00r198 375 0 2 :=
  (runD V_n00r198.down c_n00w370.down (by decide) (by decide))

private def F_n00r199 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (373, 2)]
private def I_n00r199 : List (ℕ × ℕ) := [(0, 1), (3, 13356890628), (13356890630, 13356890631), (13454469945, 13454469946), (13454469948, 26811360573), (26811360575, 26811360576)]
private def V_n00r199 : PLift (RootOK F_n00r199 I_n00r199 = true) := ⟨by decide +kernel⟩
private def c_n00w371 : PLift ((go 2 F_n00r199 (pp F_n00r199) (ps F_n00r199) 375 0 I_n00r199 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n198 : Ext F_n00r199 375 0 2 :=
  (runD V_n00r199.down c_n00w371.down (by decide) (by decide))

private def F_n00r200 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (373, 3)]
private def I_n00r200 : List (ℕ × ℕ) := [(0, 1), (3, 4982120397552), (4982120397554, 4982120397555), (5018517289485, 5018517289486), (5018517289488, 10000637687037), (10000637687039, 10000637687040)]
private def V_n00r200 : PLift (RootOK F_n00r200 I_n00r200 = true) := ⟨by decide +kernel⟩
private def c_n00w372 : PLift ((go 2 F_n00r200 (pp F_n00r200) (ps F_n00r200) 375 0 I_n00r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n199 : Ext F_n00r200 375 0 2 :=
  (runD V_n00r200.down c_n00w372.down (by decide) (by decide))

private def F_n00r201 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (373, 4)]
private def I_n00r201 : List (ℕ × ℕ) := [(0, 1), (3, 1858330908480204), (1858330908480206, 1858330908480207), (1871906948977905, 1871906948977906), (1871906948977908, 3730237857458109), (3730237857458111, 3730237857458112)]
private def V_n00r201 : PLift (RootOK F_n00r201 I_n00r201 = true) := ⟨by decide +kernel⟩
private def c_n00w373 : PLift ((go 2 F_n00r201 (pp F_n00r201) (ps F_n00r201) 375 0 I_n00r201 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n200 : Ext F_n00r201 375 0 2 :=
  (runD V_n00r201.down c_n00w373.down (by decide) (by decide))

private def c_n00w374 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 375 379 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r202 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (379, 1)]
private def I_n00r202 : List (ℕ × ℕ) := [(0, 1), (3, 36381762), (36381764, 36381765), (36651195, 36651196), (36651198, 73032957), (73032959, 73032960)]
private def V_n00r202 : PLift (RootOK F_n00r202 I_n00r202 = true) := ⟨by decide +kernel⟩
private def c_n00w375 : PLift ((go 2 F_n00r202 (pp F_n00r202) (ps F_n00r202) 381 0 I_n00r202 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n201 : Ext F_n00r202 381 0 2 :=
  (runD V_n00r202.down c_n00w375.down (by decide) (by decide))

private def F_n00r203 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (379, 2)]
private def I_n00r203 : List (ℕ × ℕ) := [(0, 1), (3, 13788881124), (13788881126, 13788881127), (13890802905, 13890802906), (13890802908, 27679684029), (27679684031, 27679684032)]
private def V_n00r203 : PLift (RootOK F_n00r203 I_n00r203 = true) := ⟨by decide +kernel⟩
private def c_n00w376 : PLift ((go 2 F_n00r203 (pp F_n00r203) (ps F_n00r203) 381 0 I_n00r203 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n202 : Ext F_n00r203 381 0 2 :=
  (runD V_n00r203.down c_n00w376.down (by decide) (by decide))

private def F_n00r204 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (379, 3)]
private def I_n00r204 : List (ℕ × ℕ) := [(0, 1), (3, 5225986139322), (5225986139324, 5225986139325), (5264614300995, 5264614300996), (5264614300998, 10490600440317), (10490600440319, 10490600440320)]
private def V_n00r204 : PLift (RootOK F_n00r204 I_n00r204 = true) := ⟨by decide +kernel⟩
private def c_n00w377 : PLift ((go 2 F_n00r204 (pp F_n00r204) (ps F_n00r204) 381 0 I_n00r204 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n203 : Ext F_n00r204 381 0 2 :=
  (runD V_n00r204.down c_n00w377.down (by decide) (by decide))

private def F_n00r205 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 1), (379, 4)]
private def I_n00r205 : List (ℕ × ℕ) := [(0, 1), (3, 1980648746996364), (1980648746996366, 1980648746996367), (1995288820077105, 1995288820077106), (1995288820077108, 3975937567073469), (3975937567073471, 3975937567073472)]
private def V_n00r205 : PLift (RootOK F_n00r205 I_n00r205 = true) := ⟨by decide +kernel⟩
private def c_n00w378 : PLift ((go 2 F_n00r205 (pp F_n00r205) (ps F_n00r205) 381 0 I_n00r205 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n204 : Ext F_n00r205 381 0 2 :=
  (runD V_n00r205.down c_n00w378.down (by decide) (by decide))

private def c_n00w379 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 381 383 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w380 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 383 385 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w381 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 385 397 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w382 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 397 401 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w383 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 401 409 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w384 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 409 419 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w385 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 419 421 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w386 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 421 431 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w387 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 431 439 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w388 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 439 457 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w389 : PLift ((go 3 F_n00r157 (pp F_n00r157) (ps F_n00r157) 457 0 I_n00r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n205 : Ext F_n00r157 309 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n00r157.down c_n00w321.down (by decide) (by decide)) (ext_peel (p := 311) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n157, n00n158, n00n159, n00n160]) (by decide))) (ext_split (ext_peel (p := 313) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n161, n00n162, n00n163, n00n164]) (by decide)) (runD V_n00r157.down c_n00w330.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 317) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n165, n00n166, n00n167, n00n168]) (by decide)) (runD V_n00r157.down c_n00w335.down (by decide) (by decide))) (ext_split (ext_peel (p := 331) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n169, n00n170, n00n171, n00n172]) (by decide)) (runD V_n00r157.down c_n00w340.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 337) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n173, n00n174, n00n175, n00n176]) (by decide)) (runD V_n00r157.down c_n00w345.down (by decide) (by decide))) (ext_split (ext_peel (p := 347) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n177, n00n178, n00n179, n00n180]) (by decide)) (ext_peel (p := 349) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n181, n00n182, n00n183, n00n184]) (by decide)))) (ext_split (ext_split (runD V_n00r157.down c_n00w354.down (by decide) (by decide)) (ext_peel (p := 353) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n185, n00n186, n00n187, n00n188]) (by decide))) (ext_split (runD V_n00r157.down c_n00w359.down (by decide) (by decide)) (ext_peel (p := 359) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n189, n00n190, n00n191, n00n192]) (by decide)))))) (ext_split (ext_split (ext_split (ext_split (runD V_n00r157.down c_n00w364.down (by decide) (by decide)) (ext_peel (p := 367) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n193, n00n194, n00n195, n00n196]) (by decide))) (ext_split (runD V_n00r157.down c_n00w369.down (by decide) (by decide)) (ext_peel (p := 373) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n197, n00n198, n00n199, n00n200]) (by decide)))) (ext_split (ext_split (runD V_n00r157.down c_n00w374.down (by decide) (by decide)) (ext_peel (p := 379) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n201, n00n202, n00n203, n00n204]) (by decide))) (ext_split (runD V_n00r157.down c_n00w379.down (by decide) (by decide)) (runD V_n00r157.down c_n00w380.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n00r157.down c_n00w381.down (by decide) (by decide)) (runD V_n00r157.down c_n00w382.down (by decide) (by decide))) (ext_split (runD V_n00r157.down c_n00w383.down (by decide) (by decide)) (runD V_n00r157.down c_n00w384.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n00r157.down c_n00w385.down (by decide) (by decide)) (runD V_n00r157.down c_n00w386.down (by decide) (by decide))) (ext_split (runD V_n00r157.down c_n00w387.down (by decide) (by decide)) (ext_split (runD V_n00r157.down c_n00w388.down (by decide) (by decide)) (runD V_n00r157.down c_n00w389.down (by decide) (by decide))))))))

private def F_n00r206 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2)]
private def I_n00r206 : List (ℕ × ℕ) := [(0, 1), (3, 29315130), (29315132, 29315133), (29688435, 29688436), (29688438, 59003565), (59003567, 59003568)]
private def V_n00r206 : PLift (RootOK F_n00r206 I_n00r206 = true) := ⟨by decide +kernel⟩
private def c_n00w390 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 309 311 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r207 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (311, 1)]
private def I_n00r207 : List (ℕ × ℕ) := [(0, 1), (3, 9176009928), (9176009930, 9176009931), (9233103285, 9233103286), (9233103288, 18409113213), (18409113215, 18409113216)]
private def V_n00r207 : PLift (RootOK F_n00r207 I_n00r207 = true) := ⟨by decide +kernel⟩
private def c_n00w391 : PLift ((go 2 F_n00r207 (pp F_n00r207) (ps F_n00r207) 313 0 I_n00r207 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n206 : Ext F_n00r207 313 0 2 :=
  (runD V_n00r207.down c_n00w391.down (by decide) (by decide))

private def F_n00r208 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (311, 2)]
private def I_n00r208 : List (ℕ × ℕ) := [(0, 1), (3, 2853798092106), (2853798092108, 2853798092109), (2871495121635, 2871495121636), (2871495121638, 5725293213741), (5725293213743, 5725293213744)]
private def V_n00r208 : PLift (RootOK F_n00r208 I_n00r208 = true) := ⟨by decide +kernel⟩
private def c_n00w392 : PLift ((go 2 F_n00r208 (pp F_n00r208) (ps F_n00r208) 313 0 I_n00r208 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n207 : Ext F_n00r208 313 0 2 :=
  (runD V_n00r208.down c_n00w392.down (by decide) (by decide))

private def F_n00r209 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (311, 3)]
private def I_n00r209 : List (ℕ × ℕ) := [(0, 1), (3, 887531265649464), (887531265649466, 887531265649467), (893034982828485, 893034982828486), (893034982828488, 1780566248477949), (1780566248477951, 1780566248477952)]
private def V_n00r209 : PLift (RootOK F_n00r209 I_n00r209 = true) := ⟨by decide +kernel⟩
private def c_n00w393 : PLift ((go 2 F_n00r209 (pp F_n00r209) (ps F_n00r209) 313 0 I_n00r209 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n208 : Ext F_n00r209 313 0 2 :=
  (runD V_n00r209.down c_n00w393.down (by decide) (by decide))

private def F_n00r210 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (313, 1)]
private def I_n00r210 : List (ℕ × ℕ) := [(0, 1), (3, 9234640194), (9234640196, 9234640197), (9292480155, 9292480156), (9292480158, 18527120349), (18527120351, 18527120352)]
private def V_n00r210 : PLift (RootOK F_n00r210 I_n00r210 = true) := ⟨by decide +kernel⟩
private def c_n00w394 : PLift ((go 2 F_n00r210 (pp F_n00r210) (ps F_n00r210) 315 0 I_n00r210 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n209 : Ext F_n00r210 315 0 2 :=
  (runD V_n00r210.down c_n00w394.down (by decide) (by decide))

private def F_n00r211 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (313, 2)]
private def I_n00r211 : List (ℕ × ℕ) := [(0, 1), (3, 2890501385226), (2890501385228, 2890501385229), (2908546288515, 2908546288516), (2908546288518, 5799047673741), (5799047673743, 5799047673744)]
private def V_n00r211 : PLift (RootOK F_n00r211 I_n00r211 = true) := ⟨by decide +kernel⟩
private def c_n00w395 : PLift ((go 2 F_n00r211 (pp F_n00r211) (ps F_n00r211) 315 0 I_n00r211 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n210 : Ext F_n00r211 315 0 2 :=
  (runD V_n00r211.down c_n00w395.down (by decide) (by decide))

private def F_n00r212 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (313, 3)]
private def I_n00r212 : List (ℕ × ℕ) := [(0, 1), (3, 904726992580242), (904726992580244, 904726992580245), (910374988305195, 910374988305196), (910374988305198, 1815101980885437), (1815101980885439, 1815101980885440)]
private def V_n00r212 : PLift (RootOK F_n00r212 I_n00r212 = true) := ⟨by decide +kernel⟩
private def c_n00w396 : PLift ((go 2 F_n00r212 (pp F_n00r212) (ps F_n00r212) 315 0 I_n00r212 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n211 : Ext F_n00r212 315 0 2 :=
  (runD V_n00r212.down c_n00w396.down (by decide) (by decide))

private def c_n00w397 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 315 317 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r213 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (317, 1)]
private def I_n00r213 : List (ℕ × ℕ) := [(0, 1), (3, 9351900726), (9351900728, 9351900729), (9411233895, 9411233896), (9411233898, 18763134621), (18763134623, 18763134624)]
private def V_n00r213 : PLift (RootOK F_n00r213 I_n00r213 = true) := ⟨by decide +kernel⟩
private def c_n00w398 : PLift ((go 2 F_n00r213 (pp F_n00r213) (ps F_n00r213) 319 0 I_n00r213 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n212 : Ext F_n00r213 319 0 2 :=
  (runD V_n00r213.down c_n00w398.down (by decide) (by decide))

private def F_n00r214 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (317, 2)]
private def I_n00r214 : List (ℕ × ℕ) := [(0, 1), (3, 2964611534658), (2964611534660, 2964611534661), (2983361144715, 2983361144716), (2983361144718, 5947972679373), (5947972679375, 5947972679376)]
private def V_n00r214 : PLift (RootOK F_n00r214 I_n00r214 = true) := ⟨by decide +kernel⟩
private def c_n00w399 : PLift ((go 2 F_n00r214 (pp F_n00r214) (ps F_n00r214) 319 0 I_n00r214 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n213 : Ext F_n00r214 319 0 2 :=
  (runD V_n00r214.down c_n00w399.down (by decide) (by decide))

private def F_n00r215 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (317, 3)]
private def I_n00r215 : List (ℕ × ℕ) := [(0, 1), (3, 939781915491102), (939781915491104, 939781915491105), (945725482874655, 945725482874656), (945725482874658, 1885507398365757), (1885507398365759, 1885507398365760)]
private def V_n00r215 : PLift (RootOK F_n00r215 I_n00r215 = true) := ⟨by decide +kernel⟩
private def c_n00w400 : PLift ((go 2 F_n00r215 (pp F_n00r215) (ps F_n00r215) 319 0 I_n00r215 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n214 : Ext F_n00r215 319 0 2 :=
  (runD V_n00r215.down c_n00w400.down (by decide) (by decide))

private def c_n00w401 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 319 331 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r216 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (331, 1)]
private def I_n00r216 : List (ℕ × ℕ) := [(0, 1), (3, 9762312588), (9762312590, 9762312591), (9826871985, 9826871986), (9826871988, 19589184573), (19589184575, 19589184576)]
private def V_n00r216 : PLift (RootOK F_n00r216 I_n00r216 = true) := ⟨by decide +kernel⟩
private def c_n00w402 : PLift ((go 2 F_n00r216 (pp F_n00r216) (ps F_n00r216) 333 0 I_n00r216 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n215 : Ext F_n00r216 333 0 2 :=
  (runD V_n00r216.down c_n00w402.down (by decide) (by decide))

private def F_n00r217 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (331, 2)]
private def I_n00r217 : List (ℕ × ℕ) := [(0, 1), (3, 3231384471186), (3231384471188, 3231384471189), (3252694627035, 3252694627036), (3252694627038, 6484079098221), (6484079098223, 6484079098224)]
private def V_n00r217 : PLift (RootOK F_n00r217 I_n00r217 = true) := ⟨by decide +kernel⟩
private def c_n00w403 : PLift ((go 2 F_n00r217 (pp F_n00r217) (ps F_n00r217) 333 0 I_n00r217 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n216 : Ext F_n00r217 333 0 2 :=
  (runD V_n00r217.down c_n00w403.down (by decide) (by decide))

private def F_n00r218 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (331, 3)]
private def I_n00r218 : List (ℕ × ℕ) := [(0, 1), (3, 1069588318967124), (1069588318967126, 1069588318967127), (1076641921548585, 1076641921548586), (1076641921548588, 2146230240515709), (2146230240515711, 2146230240515712)]
private def V_n00r218 : PLift (RootOK F_n00r218 I_n00r218 = true) := ⟨by decide +kernel⟩
private def c_n00w404 : PLift ((go 2 F_n00r218 (pp F_n00r218) (ps F_n00r218) 333 0 I_n00r218 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n217 : Ext F_n00r218 333 0 2 :=
  (runD V_n00r218.down c_n00w404.down (by decide) (by decide))

private def c_n00w405 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 333 337 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r219 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (337, 1)]
private def I_n00r219 : List (ℕ × ℕ) := [(0, 1), (3, 9938203386), (9938203388, 9938203389), (10005002595, 10005002596), (10005002598, 19943205981), (19943205983, 19943205984)]
private def V_n00r219 : PLift (RootOK F_n00r219 I_n00r219 = true) := ⟨by decide +kernel⟩
private def c_n00w406 : PLift ((go 2 F_n00r219 (pp F_n00r219) (ps F_n00r219) 339 0 I_n00r219 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n218 : Ext F_n00r219 339 0 2 :=
  (runD V_n00r219.down c_n00w406.down (by decide) (by decide))

private def F_n00r220 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (337, 2)]
private def I_n00r220 : List (ℕ × ℕ) := [(0, 1), (3, 3349233545658), (3349233545660, 3349233545661), (3371685874515, 3371685874516), (3371685874518, 6720919420173), (6720919420175, 6720919420176)]
private def V_n00r220 : PLift (RootOK F_n00r220 I_n00r220 = true) := ⟨by decide +kernel⟩
private def c_n00w407 : PLift ((go 2 F_n00r220 (pp F_n00r220) (ps F_n00r220) 339 0 I_n00r220 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n219 : Ext F_n00r220 339 0 2 :=
  (runD V_n00r220.down c_n00w407.down (by decide) (by decide))

private def F_n00r221 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (337, 3)]
private def I_n00r221 : List (ℕ × ℕ) := [(0, 1), (3, 1128691763891322), (1128691763891324, 1128691763891325), (1136258139711555, 1136258139711556), (1136258139711558, 2264949903602877), (2264949903602879, 2264949903602880)]
private def V_n00r221 : PLift (RootOK F_n00r221 I_n00r221 = true) := ⟨by decide +kernel⟩
private def c_n00w408 : PLift ((go 2 F_n00r221 (pp F_n00r221) (ps F_n00r221) 339 0 I_n00r221 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n220 : Ext F_n00r221 339 0 2 :=
  (runD V_n00r221.down c_n00w408.down (by decide) (by decide))

private def c_n00w409 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 339 347 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r222 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (347, 1)]
private def I_n00r222 : List (ℕ × ℕ) := [(0, 1), (3, 10231354716), (10231354718, 10231354719), (10301886945, 10301886946), (10301886948, 20533241661), (20533241663, 20533241664)]
private def V_n00r222 : PLift (RootOK F_n00r222 I_n00r222 = true) := ⟨by decide +kernel⟩
private def c_n00w410 : PLift ((go 2 F_n00r222 (pp F_n00r222) (ps F_n00r222) 349 0 I_n00r222 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n221 : Ext F_n00r222 349 0 2 :=
  (runD V_n00r222.down c_n00w410.down (by decide) (by decide))

private def F_n00r223 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (347, 2)]
private def I_n00r223 : List (ℕ × ℕ) := [(0, 1), (3, 3550339091058), (3550339091060, 3550339091061), (3574754769915, 3574754769916), (3574754769918, 7125093860973), (7125093860975, 7125093860976)]
private def V_n00r223 : PLift (RootOK F_n00r223 I_n00r223 = true) := ⟨by decide +kernel⟩
private def c_n00w411 : PLift ((go 2 F_n00r223 (pp F_n00r223) (ps F_n00r223) 349 0 I_n00r223 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n222 : Ext F_n00r223 349 0 2 :=
  (runD V_n00r223.down c_n00w411.down (by decide) (by decide))

private def F_n00r224 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (347, 3)]
private def I_n00r224 : List (ℕ × ℕ) := [(0, 1), (3, 1231967723601732), (1231967723601734, 1231967723601735), (1240439905160505, 1240439905160506), (1240439905160508, 2472407628762237), (2472407628762239, 2472407628762240)]
private def V_n00r224 : PLift (RootOK F_n00r224 I_n00r224 = true) := ⟨by decide +kernel⟩
private def c_n00w412 : PLift ((go 2 F_n00r224 (pp F_n00r224) (ps F_n00r224) 349 0 I_n00r224 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n223 : Ext F_n00r224 349 0 2 :=
  (runD V_n00r224.down c_n00w412.down (by decide) (by decide))

private def F_n00r225 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (349, 1)]
private def I_n00r225 : List (ℕ × ℕ) := [(0, 1), (3, 10289984982), (10289984984, 10289984985), (10361263815, 10361263816), (10361263818, 20651248797), (20651248799, 20651248800)]
private def V_n00r225 : PLift (RootOK F_n00r225 I_n00r225 = true) := ⟨by decide +kernel⟩
private def c_n00w413 : PLift ((go 2 F_n00r225 (pp F_n00r225) (ps F_n00r225) 351 0 I_n00r225 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n224 : Ext F_n00r225 351 0 2 :=
  (runD V_n00r225.down c_n00w413.down (by decide) (by decide))

private def F_n00r226 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (349, 2)]
private def I_n00r226 : List (ℕ × ℕ) := [(0, 1), (3, 3591263763330), (3591263763332, 3591263763333), (3616081071435, 3616081071436), (3616081071438, 7207344834765), (7207344834767, 7207344834768)]
private def V_n00r226 : PLift (RootOK F_n00r226 I_n00r226 = true) := ⟨by decide +kernel⟩
private def c_n00w414 : PLift ((go 2 F_n00r226 (pp F_n00r226) (ps F_n00r226) 351 0 I_n00r226 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n225 : Ext F_n00r226 351 0 2 :=
  (runD V_n00r226.down c_n00w414.down (by decide) (by decide))

private def F_n00r227 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (349, 3)]
private def I_n00r227 : List (ℕ × ℕ) := [(0, 1), (3, 1253351112406782), (1253351112406784, 1253351112406785), (1262012293930815, 1262012293930816), (1262012293930818, 2515363406337597), (2515363406337599, 2515363406337600)]
private def V_n00r227 : PLift (RootOK F_n00r227 I_n00r227 = true) := ⟨by decide +kernel⟩
private def c_n00w415 : PLift ((go 2 F_n00r227 (pp F_n00r227) (ps F_n00r227) 351 0 I_n00r227 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n226 : Ext F_n00r227 351 0 2 :=
  (runD V_n00r227.down c_n00w415.down (by decide) (by decide))

private def c_n00w416 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 351 353 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n00r228 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (353, 1)]
private def I_n00r228 : List (ℕ × ℕ) := [(0, 1), (3, 10407245514), (10407245516, 10407245517), (10480017555, 10480017556), (10480017558, 20887263069), (20887263071, 20887263072)]
private def V_n00r228 : PLift (RootOK F_n00r228 I_n00r228 = true) := ⟨by decide +kernel⟩
private def c_n00w417 : PLift ((go 2 F_n00r228 (pp F_n00r228) (ps F_n00r228) 355 0 I_n00r228 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n227 : Ext F_n00r228 355 0 2 :=
  (runD V_n00r228.down c_n00w417.down (by decide) (by decide))

private def F_n00r229 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (353, 2)]
private def I_n00r229 : List (ℕ × ℕ) := [(0, 1), (3, 3673816671066), (3673816671068, 3673816671069), (3699446196915, 3699446196916), (3699446196918, 7373262867981), (7373262867983, 7373262867984)]
private def V_n00r229 : PLift (RootOK F_n00r229 I_n00r229 = true) := ⟨by decide +kernel⟩
private def c_n00w418 : PLift ((go 2 F_n00r229 (pp F_n00r229) (ps F_n00r229) 355 0 I_n00r229 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n228 : Ext F_n00r229 355 0 2 :=
  (runD V_n00r229.down c_n00w418.down (by decide) (by decide))

private def F_n00r230 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 2), (353, 3)]
private def I_n00r230 : List (ℕ × ℕ) := [(0, 1), (3, 1296857343890922), (1296857343890924, 1296857343890925), (1305904507510995, 1305904507510996), (1305904507510998, 2602761851401917), (2602761851401919, 2602761851401920)]
private def V_n00r230 : PLift (RootOK F_n00r230 I_n00r230 = true) := ⟨by decide +kernel⟩
private def c_n00w419 : PLift ((go 2 F_n00r230 (pp F_n00r230) (ps F_n00r230) 355 0 I_n00r230 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n229 : Ext F_n00r230 355 0 2 :=
  (runD V_n00r230.down c_n00w419.down (by decide) (by decide))

private def c_n00w420 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 355 367 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w421 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 367 373 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w422 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 373 379 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w423 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 379 383 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w424 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 383 389 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w425 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 389 397 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w426 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 397 401 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w427 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 401 409 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w428 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 409 421 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w429 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 421 433 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w430 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 433 449 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w431 : PLift ((go 3 F_n00r206 (pp F_n00r206) (ps F_n00r206) 449 0 I_n00r206 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n230 : Ext F_n00r206 309 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (runD V_n00r206.down c_n00w390.down (by decide) (by decide)) (ext_split (ext_peel (p := 311) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n206, n00n207, n00n208]) (by decide)) (ext_peel (p := 313) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n209, n00n210, n00n211]) (by decide)))) (ext_split (runD V_n00r206.down c_n00w397.down (by decide) (by decide)) (ext_split (ext_peel (p := 317) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n212, n00n213, n00n214]) (by decide)) (runD V_n00r206.down c_n00w401.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 331) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n215, n00n216, n00n217]) (by decide)) (ext_split (runD V_n00r206.down c_n00w405.down (by decide) (by decide)) (ext_peel (p := 337) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n218, n00n219, n00n220]) (by decide)))) (ext_split (ext_split (runD V_n00r206.down c_n00w409.down (by decide) (by decide)) (ext_peel (p := 347) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n221, n00n222, n00n223]) (by decide))) (ext_split (ext_peel (p := 349) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n224, n00n225, n00n226]) (by decide)) (runD V_n00r206.down c_n00w416.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 353) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n00n227, n00n228, n00n229]) (by decide)) (ext_split (runD V_n00r206.down c_n00w420.down (by decide) (by decide)) (runD V_n00r206.down c_n00w421.down (by decide) (by decide)))) (ext_split (runD V_n00r206.down c_n00w422.down (by decide) (by decide)) (ext_split (runD V_n00r206.down c_n00w423.down (by decide) (by decide)) (runD V_n00r206.down c_n00w424.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n00r206.down c_n00w425.down (by decide) (by decide)) (ext_split (runD V_n00r206.down c_n00w426.down (by decide) (by decide)) (runD V_n00r206.down c_n00w427.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n00r206.down c_n00w428.down (by decide) (by decide)) (runD V_n00r206.down c_n00w429.down (by decide) (by decide))) (ext_split (runD V_n00r206.down c_n00w430.down (by decide) (by decide)) (runD V_n00r206.down c_n00w431.down (by decide) (by decide)))))))

private def F_n00r231 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 3)]
private def I_n00r231 : List (ℕ × ℕ) := [(0, 1), (3, 8999746452), (8999746454, 8999746455), (9114349545, 9114349546), (9114349548, 18114095997), (18114095999, 18114096000)]
private def V_n00r231 : PLift (RootOK F_n00r231 I_n00r231 = true) := ⟨by decide +kernel⟩
private def c_n00w432 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 309 313 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w433 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 313 317 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w434 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 317 331 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w435 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 331 337 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w436 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 337 347 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w437 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 347 349 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w438 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 349 353 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w439 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 353 359 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w440 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 359 367 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w441 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 367 373 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w442 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 373 383 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w443 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 383 397 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w444 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 397 409 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w445 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 409 431 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w446 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 431 461 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w447 : PLift ((go 3 F_n00r231 (pp F_n00r231) (ps F_n00r231) 461 0 I_n00r231 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n231 : Ext F_n00r231 309 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (runD V_n00r231.down c_n00w432.down (by decide) (by decide)) (runD V_n00r231.down c_n00w433.down (by decide) (by decide))) (ext_split (runD V_n00r231.down c_n00w434.down (by decide) (by decide)) (runD V_n00r231.down c_n00w435.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n00r231.down c_n00w436.down (by decide) (by decide)) (runD V_n00r231.down c_n00w437.down (by decide) (by decide))) (ext_split (runD V_n00r231.down c_n00w438.down (by decide) (by decide)) (runD V_n00r231.down c_n00w439.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n00r231.down c_n00w440.down (by decide) (by decide)) (runD V_n00r231.down c_n00w441.down (by decide) (by decide))) (ext_split (runD V_n00r231.down c_n00w442.down (by decide) (by decide)) (runD V_n00r231.down c_n00w443.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n00r231.down c_n00w444.down (by decide) (by decide)) (runD V_n00r231.down c_n00w445.down (by decide) (by decide))) (ext_split (runD V_n00r231.down c_n00w446.down (by decide) (by decide)) (runD V_n00r231.down c_n00w447.down (by decide) (by decide))))))

private def F_n00r232 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (307, 4)]
private def I_n00r232 : List (ℕ × ℕ) := [(0, 1), (3, 2762922162306), (2762922162308, 2762922162309), (2798105310315, 2798105310316), (2798105310318, 5561027472621), (5561027472623, 5561027472624)]
private def V_n00r232 : PLift (RootOK F_n00r232 I_n00r232 = true) := ⟨by decide +kernel⟩
private def c_n00w448 : PLift ((go 3 F_n00r232 (pp F_n00r232) (ps F_n00r232) 309 317 I_n00r232 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w449 : PLift ((go 3 F_n00r232 (pp F_n00r232) (ps F_n00r232) 317 337 I_n00r232 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w450 : PLift ((go 3 F_n00r232 (pp F_n00r232) (ps F_n00r232) 337 353 I_n00r232 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w451 : PLift ((go 3 F_n00r232 (pp F_n00r232) (ps F_n00r232) 353 373 I_n00r232 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w452 : PLift ((go 3 F_n00r232 (pp F_n00r232) (ps F_n00r232) 373 397 I_n00r232 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w453 : PLift ((go 3 F_n00r232 (pp F_n00r232) (ps F_n00r232) 397 439 I_n00r232 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n00w454 : PLift ((go 3 F_n00r232 (pp F_n00r232) (ps F_n00r232) 439 0 I_n00r232 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n00n232 : Ext F_n00r232 309 0 3 :=
  (ext_split (ext_split (runD V_n00r232.down c_n00w448.down (by decide) (by decide)) (ext_split (runD V_n00r232.down c_n00w449.down (by decide) (by decide)) (runD V_n00r232.down c_n00w450.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n00r232.down c_n00w451.down (by decide) (by decide)) (runD V_n00r232.down c_n00w452.down (by decide) (by decide))) (ext_split (runD V_n00r232.down c_n00w453.down (by decide) (by decide)) (runD V_n00r232.down c_n00w454.down (by decide) (by decide)))))

private lemma k_0 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (197, 2, true)] 199 0 3 (10 ^ 21) :=
  linkI (p := 197) (a := 2) (ex := true) (fun e _ hex => by obtain rfl := hex rfl; exact n00n156)

private lemma k_1 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (307, 1, false)] 309 0 3 (10 ^ 21) :=
  linkI (p := 307) (a := 1) (ex := false) (fun e hae _ => ext_from (E := 4) (by norm_num) (by decide) (fun e h1 h2 => by interval_cases e; exacts [n00n205, n00n230, n00n231, n00n232]) e hae)

end Erdos470S173Ln00

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1]
  exact ⟨Erdos470S173Ln00.k_0, Erdos470S173Ln00.k_1⟩
